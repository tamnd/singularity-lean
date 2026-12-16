/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Singularity.Charts.RealExtension

/-!
# A field of representatives

Step 2 of the proof of Theorem 5.2.5(a) in Volume 10 of the handbook. Let `L ⊇ k` be an algebraically closed field with a real valuation `w` that is trivial on `k`. A maximal subfield `F ⊇ k` of `L` on which `w` is trivial is algebraically closed, and it is a field of representatives: every element `y` of the valuation ring of `w` is congruent to an element of `F` modulo the maximal ideal.

## Main results

* `Charts.valuation_eq_one_of_isAlgebraic`: if `w` is trivial on `F`, it is trivial on the nonzero elements algebraic over `F`.
* `Charts.exists_fieldOfRepresentatives`: Step 2, a field of representatives exists.
* `Charts.isAlgClosed_residueField_of_representatives`: a valuation whose residues all come from an algebraically closed field `F` has a residue field isomorphic to `F`.

## The proof

The union of a chain of subfields on which `w` is trivial is again one, so by Zorn's lemma there is a maximal one, `F`. If `x` is algebraic over `F` and nonzero, then `w(x)^n = w(c) = 1` for some `n ≥ 1` and `c ∈ F` (`Charts.exists_pow_valuation_eq_of_isAlgebraic`), so `w(x) = 1`. So `w` is trivial on `F(x)`, and `x ∈ F` by maximality. As `L` is algebraically closed, so is `F`. Let `y` be an element with `w(y) ≤ 1` and suppose that `w(y - c) = 1` for every `c ∈ F`. A nonzero polynomial `h` over `F` splits into linear factors, so `w(h(y)) = 1`. Every element of `F(y)` is a quotient of two such values, so `w` is trivial on `F(y)`, and `y ∈ F` by maximality. Then `c = y` gives `w(y - c) = 0`, a contradiction. The book phrases the last step with the residue field: the residue `ξ` of `y` would be transcendental over the residues of `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial IntermediateField

universe u

namespace Singularity

namespace Charts

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (w : Valuation L ℝ≥0)

/-- If the real valuation `w` is trivial on the intermediate field `F`, it is trivial on the nonzero elements of `L` that are algebraic over `F`. -/
theorem valuation_eq_one_of_isAlgebraic {F : IntermediateField k L}
    (hF : ∀ x ∈ F, x ≠ 0 → w x = 1) {x : L} (hx : IsAlgebraic F x) (hx0 : x ≠ 0) : w x = 1 := by
  obtain ⟨n, hn, c, hc0, hc⟩ := exists_pow_valuation_eq_of_isAlgebraic w hx hx0
  rw [hF (algebraMap F L c) c.2 ((_root_.map_ne_zero _).2 hc0), map_pow] at hc
  exact (pow_eq_one_iff_of_nonneg (by positivity) hn.ne').1 hc

/-- If `F` is maximal among the intermediate fields on which `w` is trivial, and `w` is trivial on `F(x)`, then `x ∈ F`. -/
theorem mem_of_maximal {F : IntermediateField k L}
    (hF : Maximal (fun E : IntermediateField k L => ∀ x ∈ E, x ≠ 0 → w x = 1) F) {x : L}
    (hx : ∀ z ∈ F⟮x⟯, z ≠ 0 → w z = 1) : x ∈ F := by
  refine hF.2 (y := F⟮x⟯.restrictScalars k) (fun z hz => hx z ((mem_restrictScalars k).1 hz))
    (fun z hz => ?_) ((mem_restrictScalars k).2 (mem_adjoin_simple_self F x))
  rw [restrictScalars_adjoin]
  exact subset_adjoin k _ (Or.inl hz)

/-- A maximal intermediate field `F` on which `w` is trivial contains every element of `L` that is algebraic over `F`. -/
theorem mem_of_isAlgebraic_of_maximal {F : IntermediateField k L}
    (hF : Maximal (fun E : IntermediateField k L => ∀ x ∈ E, x ≠ 0 → w x = 1) F) {x : L}
    (hx : IsAlgebraic F x) : x ∈ F := by
  have := isAlgebraic_adjoin_simple hx.isIntegral
  refine mem_of_maximal w hF fun z hz hz0 => valuation_eq_one_of_isAlgebraic w hF.1 ?_ hz0
  exact (isAlgebraic_iff (x := (⟨z, hz⟩ : F⟮x⟯))).1 (Algebra.IsAlgebraic.isAlgebraic _)

/-- A maximal intermediate field `F` on which `w` is trivial is algebraically closed when `L` is. -/
theorem isAlgClosed_of_maximal [IsAlgClosed L] {F : IntermediateField k L}
    (hF : Maximal (fun E : IntermediateField k L => ∀ x ∈ E, x ≠ 0 → w x = 1) F) :
    IsAlgClosed F := by
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero L p (degree_pos_of_irreducible hirr).ne'
  have hyF : y ∈ F := mem_of_isAlgebraic_of_maximal w hF ⟨p, hmon.ne_zero, hy⟩
  have h : algebraMap F L (p.eval ⟨y, hyF⟩) = 0 := by
    rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply]
    exact hy
  exact ⟨⟨y, hyF⟩, (algebraMap F L).injective (h.trans (map_zero _).symm)⟩

/-- Let `F` be a maximal intermediate field on which `w` is trivial, with `L` algebraically closed. Every `y` with `w(y) ≤ 1` is congruent to an element of `F`: `w(y - c) < 1` for some `c ∈ F`. -/
theorem exists_valuation_sub_lt_one [IsAlgClosed L] {F : IntermediateField k L}
    (hF : Maximal (fun E : IntermediateField k L => ∀ x ∈ E, x ≠ 0 → w x = 1) F) {y : L}
    (hy : w y ≤ 1) : ∃ c ∈ F, w (y - c) < 1 := by
  have := isAlgClosed_of_maximal w hF
  by_contra! h
  have hle : ∀ c ∈ F, w c ≤ 1 := fun c hc => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (hF.1 c hc hc0).le
  have h1 : ∀ c ∈ F, w (y - c) = 1 := fun c hc =>
    le_antisymm ((w.map_sub y c).trans (max_le hy (hle c hc))) (h c hc)
  have hQ : ∀ Q : F[X], Q ≠ 0 → w (aeval y Q) = 1 := by
    intro Q hQ
    rw [(IsAlgClosed.splits Q).eq_prod_roots, map_mul, aeval_C, map_multiset_prod,
      Multiset.map_map, map_mul, map_multiset_prod, Multiset.map_map,
      hF.1 (algebraMap F L Q.leadingCoeff) Q.leadingCoeff.2
        ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hQ)), one_mul]
    refine Multiset.prod_eq_one fun z hz => ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hz
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
    exact h1 _ r.2
  have hyF : y ∈ F := by
    refine mem_of_maximal w hF fun z hz hz0 => ?_
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F z).1 hz
    have hr : r ≠ 0 := by
      rintro rfl
      simp at hz0
    have hs : s ≠ 0 := by
      rintro rfl
      simp at hz0
    rw [map_div₀, hQ r hr, hQ s hs, div_one]
  simpa using h1 y hyF

variable (k)

/-- **Theorem 5.2.5(a), Step 2**, a field of representatives. Let `L ⊇ k` be algebraically closed, with a real valuation `w` that is trivial on `k`. There is an algebraically closed intermediate field `F` on which `w` is trivial, such that every `y` with `w(y) ≤ 1` is congruent to an element `c` of `F`: `w(y - c) < 1`. -/
theorem exists_fieldOfRepresentatives [IsAlgClosed L]
    (hw : ∀ c : k, c ≠ 0 → w (algebraMap k L c) = 1) :
    ∃ F : IntermediateField k L, (∀ x ∈ F, x ≠ 0 → w x = 1) ∧ IsAlgClosed F ∧
      ∀ y, w y ≤ 1 → ∃ c ∈ F, w (y - c) < 1 := by
  have hbot : ⊥ ∈ {E : IntermediateField k L | ∀ x ∈ E, x ≠ 0 → w x = 1} := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := mem_bot.1 hx
    exact hw c (by rintro rfl; simp at hx0)
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ _ (fun c hcS hc E hE => by
    have : Nonempty c := ⟨⟨E, hE⟩⟩
    refine ⟨⨆ E : c, (E : IntermediateField k L), fun x hx hx0 => ?_,
      fun E hE => le_iSup (fun E : c => (E : IntermediateField k L)) ⟨E, hE⟩⟩
    rw [← SetLike.mem_coe, coe_iSup_of_directed hc.directedOn.directed_val,
      Set.mem_iUnion] at hx
    obtain ⟨E, hE⟩ := hx
    exact hcS E.2 x hE hx0) ⊥ hbot
  exact ⟨F, hF.1, isAlgClosed_of_maximal w hF, fun y hy => exists_valuation_sub_lt_one w hF hy⟩

/-- **The residue field is that of the representatives.** Let `v` be a valuation of `E` and let `ι : F → E` be a ring homomorphism from an algebraically closed field with `v (ι c) ≤ 1`. If each `u` with `v(u) ≤ 1` has `c` with `v(u - ι c) < 1`, then the residue field of `v` is isomorphic to `F`, so it is algebraically closed. -/
theorem isAlgClosed_residueField_of_representatives {F E : Type u} [Field F] [IsAlgClosed F]
    [Field E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (ι : F →+* E) (h1 : ∀ c, v (ι c) ≤ 1) (h : ∀ u, v u ≤ 1 → ∃ c, v (u - ι c) < 1) :
    IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) := by
  let f : F →+* v.valuationSubring := ι.codRestrict v.valuationSubring h1
  let φ := (IsLocalRing.residue v.valuationSubring).comp f
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨c, hc⟩ := h a a.2
    refine ⟨c, ?_⟩
    show Ideal.Quotient.mk _ (f c) = Ideal.Quotient.mk _ a
    rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]
    show v (ι c - (a : E)) < 1
    rw [Valuation.map_sub_swap]
    exact hc
  exact IsAlgClosed.of_ringEquiv F _ (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩)

end Charts

end Singularity
