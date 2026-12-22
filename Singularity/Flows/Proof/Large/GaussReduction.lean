/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.GaussFraction
import Singularity.Flows.Proof.Large.IntegralPoly

/-!
# Reduction at a Gauss point

For the distance reduction for additive systems (item F33 of the plan for the proof of Statement F,
track T-D), integral elements of `K'(s)` at a Gauss point `s` are reduced to rational functions
over the residue field `κ` of `K'`.

The residues of `s` are algebraically independent over `κ`, so the field they generate over `κ`
is a copy of the rational function field `κ(X)`, with `res s_i` in the place of `X_i`. The residue
of an integral element of `K'(s)` lies in that field. Composing the two gives a ring map from the
integral elements of `K'(s)` to `FractionRing κ[X]`. It kills exactly the elements of absolute
value less than `1`, sends an integral polynomial expression `G(s)` to the polynomial of residues
of the coefficients of `G`, and is onto.

## Main results

* `Singularity.LargeField.IsGaussPoint.reduce`: the reduction, a ring map.
* `Singularity.LargeField.IsGaussPoint.reduce_eq_zero_iff`: its kernel is `|x| < 1`.
* `Singularity.LargeField.IsGaussPoint.reduce_aeval`: the reduction of `G(s)`.
* `Singularity.LargeField.IsGaussPoint.reduce_surjective`: the reduction is onto.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

namespace Singularity.LargeField

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {e : ℕ} {s : Fin e → P}

/-- Every polynomial over the residue field of `K'` is, coefficient by coefficient, the residue of
a polynomial over `K'` with coefficients of absolute value at most `1`. -/
theorem exists_lift_mvPolynomial (g : MvPolynomial (Fin e) (resSubfield w K')) :
    ∃ G : MvPolynomial (Fin e) K', (∀ d, w (G.coeff d : P) ≤ 1) ∧
      ∀ d, (g.coeff d : ResidueField w) = res w (G.coeff d : P) := by
  induction g using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨c, hc, hc1, hca⟩ := mem_resSubfield.1 a.2
    refine ⟨monomial u ⟨c, hc⟩, fun d => ?_, fun d => ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact hc1
      · simp
    · rw [coeff_monomial, coeff_monomial]
      split_ifs
      · exact hca.symm
      · simp [res_zero]
  | add p q hp hq =>
    obtain ⟨G₁, h₁, h₁'⟩ := hp
    obtain ⟨G₂, h₂, h₂'⟩ := hq
    refine ⟨G₁ + G₂, fun d => ?_, fun d => ?_⟩
    · rw [show (G₁ + G₂).coeff d = G₁.coeff d + G₂.coeff d by simp, Subfield.coe_add]
      exact (w.map_add _ _).trans (max_le (h₁ d) (h₂ d))
    · rw [show (p + q).coeff d = p.coeff d + q.coeff d by simp,
        show (G₁ + G₂).coeff d = G₁.coeff d + G₂.coeff d by simp, Subfield.coe_add,
        Subfield.coe_add, res_add (h₁ d) (h₂ d), ← h₁' d, ← h₂' d]

variable (H : IsGaussPoint w K' s) (hs : ∀ i, w (s i) ≤ 1)

/-- **The reduction at a Gauss point.** An integral element `x` of `K'(s)` goes to the rational
function over the residue field of `K'` whose value at the residues of `s` is the residue of `x`. -/
noncomputable def IsGaussPoint.reduce :
    integerSubring w (K' ⊔ Subfield.closure (Set.range s)) →+*
      FractionRing (MvPolynomial (Fin e) (resSubfield w K')) :=
  (H.algebraicIndependent_res hs).reprField.toRingHom.comp <|
    RingHom.codRestrict
      ({ toFun := fun x => res w (x : P),
         map_one' := res_one,
         map_mul' := fun x y => res_mul (mem_integerSubring.1 x.2).2 (mem_integerSubring.1 y.2).2,
         map_zero' := res_zero,
         map_add' := fun x y => res_add (mem_integerSubring.1 x.2).2 (mem_integerSubring.1 y.2).2 } :
        integerSubring w (K' ⊔ Subfield.closure (Set.range s)) →+* ResidueField w)
      (IntermediateField.adjoin (resSubfield w K') (Set.range fun i => res w (s i)))
      fun x => H.res_mem_adjoin hs (mem_integerSubring.1 x.2).1 (mem_integerSubring.1 x.2).2

/-- Evaluating the reduction of `x` at the residues of `s` gives the residue of `x`. -/
theorem IsGaussPoint.aevalEquivField_reduce
    (x : integerSubring w (K' ⊔ Subfield.closure (Set.range s))) :
    ((H.algebraicIndependent_res hs).aevalEquivField (H.reduce hs x) : ResidueField w) =
      res w (x : P) :=
  congrArg Subtype.val ((H.algebraicIndependent_res hs).aevalEquivField.apply_symm_apply
    ⟨res w (x : P), H.res_mem_adjoin hs (mem_integerSubring.1 x.2).1 (mem_integerSubring.1 x.2).2⟩)

/-- The reduction of `x` vanishes exactly when `|x| < 1`. -/
theorem IsGaussPoint.reduce_eq_zero_iff
    (x : integerSubring w (K' ⊔ Subfield.closure (Set.range s))) :
    H.reduce hs x = 0 ↔ w (x : P) < 1 := by
  rw [← res_eq_zero_iff (mem_integerSubring.1 x.2).2, ← H.aevalEquivField_reduce hs x]
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  exact (map_eq_zero_iff _ (H.algebraicIndependent_res hs).aevalEquivField.injective).1
    (Subtype.ext h)

/-- Two integral elements have the same reduction exactly when they are closer than `1`. -/
theorem IsGaussPoint.reduce_eq_reduce_iff
    (x y : integerSubring w (K' ⊔ Subfield.closure (Set.range s))) :
    H.reduce hs x = H.reduce hs y ↔ w ((x : P) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, H.reduce_eq_zero_iff, AddSubgroupClass.coe_sub]

/-- An integral element of `K'` reduces to the constant given by its residue. -/
theorem IsGaussPoint.reduce_of_mem (x : integerSubring w (K' ⊔ Subfield.closure (Set.range s)))
    (hx : (x : P) ∈ K') :
    H.reduce hs x = algebraMap (resSubfield w K') _
      ⟨res w (x : P), mem_resSubfield.2 ⟨x, hx, (mem_integerSubring.1 x.2).2, rfl⟩⟩ := by
  apply (H.algebraicIndependent_res hs).aevalEquivField.injective
  apply Subtype.ext
  rw [H.aevalEquivField_reduce hs, AlgEquiv.commutes]
  rfl

/-- **Reduction of a polynomial expression.** For `G` over `K'` with coefficients of absolute
value at most `1`, `G(s)` reduces to any polynomial `g` over the residue field of `K'` whose
coefficients are the residues of those of `G`. -/
theorem IsGaussPoint.reduce_aeval {G : MvPolynomial (Fin e) K'} (hG : ∀ d, w (G.coeff d : P) ≤ 1)
    {g : MvPolynomial (Fin e) (resSubfield w K')}
    (hg : ∀ d, (g.coeff d : ResidueField w) = res w (G.coeff d : P))
    (hx : aeval s G ∈ integerSubring w (K' ⊔ Subfield.closure (Set.range s))) :
    H.reduce hs ⟨aeval s G, hx⟩ = algebraMap _ _ g := by
  have hsub : g.support ⊆ G.support := fun d hd => by
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    exact fun h0 => hd (Subtype.ext (by simp [hg d, h0, res_zero]))
  apply (H.algebraicIndependent_res hs).aevalEquivField.injective
  apply Subtype.ext
  rw [H.aevalEquivField_reduce hs, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
    res_aeval_eq_sum hs hG subset_rfl, aeval_def, eval₂_eq']
  symm
  refine (Finset.sum_subset hsub fun d _ hd => ?_).trans (Finset.sum_congr rfl fun d _ => ?_)
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, zero_mul]
  · exact congrArg (· * _) (hg d)

/-- **The reduction is onto.** A quotient `a / b` of polynomials over the residue field of `K'`
is the reduction of `A(s) / B(s)` for coefficientwise lifts `A`, `B`; here `|B(s)| = 1` because
`b ≠ 0`. -/
theorem IsGaussPoint.reduce_surjective : Function.Surjective (H.reduce hs) := by
  intro f
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin e) (resSubfield w K')) f
  obtain ⟨A, hA, hA'⟩ := exists_lift_mvPolynomial (w := w) a
  obtain ⟨B, hB, hB'⟩ := exists_lift_mvPolynomial (w := w) b
  have hE : ∀ G : MvPolynomial (Fin e) K', aeval s G ∈ K' ⊔ Subfield.closure (Set.range s) :=
    fun G => mem_sup_closure_range_iff.2 ⟨G, 1, by rw [map_one, div_one]⟩
  have hA1 := valuation_aeval_le_one hs hA
  have hB1 := valuation_aeval_le_one hs hB
  have hb0 : algebraMap _ (FractionRing (MvPolynomial (Fin e) (resSubfield w K'))) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hBu : w (aeval s B) = 1 := by
    refine le_antisymm hB1 (not_lt.1 fun h => hb0 ?_)
    rw [← H.reduce_aeval hs hB hB' (mem_integerSubring.2 ⟨hE B, hB1⟩)]
    exact (H.reduce_eq_zero_iff hs _).2 h
  have hB0 : aeval s B ≠ 0 := fun h => by simp [h] at hBu
  have hx1 : w (aeval s A / aeval s B) ≤ 1 := by
    rw [map_div₀, hBu, div_one]
    exact hA1
  refine ⟨⟨_, mem_integerSubring.2 ⟨div_mem (hE A) (hE B), hx1⟩⟩, ?_⟩
  rw [eq_div_iff hb0, ← H.reduce_aeval hs hA hA' (mem_integerSubring.2 ⟨hE A, hA1⟩),
    ← H.reduce_aeval hs hB hB' (mem_integerSubring.2 ⟨hE B, hB1⟩), ← map_mul]
  exact congrArg _ (Subtype.ext (div_mul_cancel₀ _ hB0))

end Singularity.LargeField
