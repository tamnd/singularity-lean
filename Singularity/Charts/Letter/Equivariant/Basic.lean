/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Matroid.Rank.Cardinal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Charts.GaussFlow
import Singularity.Charts.Henselization
import Singularity.Flows.Proof.Large.GaussPoint
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Basic facts for the equivariant flow letter

Block B3.5b of round R1 of Statement C (issue #1435) builds an equivariant flow letter from a
subfield `K` of `Ω = κ((t^ℝ))` finitely generated over `k`, a tuple `a` and isometric families over
`(K, a)`. This file collects the facts about `K`, `a` and `κ` that the later files of the block
feed to the inputs of the letter: a small element of `K`, the transcendence degree of the
henselization of `K(a)`, the algebraic matroid of `κ` over `k`, and Gauss tuples of radius `1`
as Gauss points.

## Main results

* `Singularity.Charts.Letter.exists_absVal_lt_one_of_isFunctionFieldIn`: a function field in `Ω`
  has a non-zero element of absolute value less than `1`.
* `Singularity.Charts.Letter.trdeg_henselizationField_adjoinTuple_le`: if `K` is finitely
  generated over `k`, then the henselization of `K(a)` has countable transcendence degree over `k`.
* `Singularity.Charts.Letter.not_isRkFinite_matroid`: if `trdeg_k κ` is uncountable, the algebraic
  matroid of `κ` over `k` does not have finite rank.
* `Singularity.Charts.IsGaussTuple.isGaussPoint`: a Gauss tuple of radius `1` over `K` is a
  Gauss point over `K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set NNReal
open scoped Cardinal

namespace Singularity.Charts.Letter

universe u

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}

/-- A function field `K` in `Ω` has a non-zero element of absolute value less than `1`: the
absolute value is non-trivial on `K`, so `K` has an element `f` with `|f| ≠ 0, 1`, and `f` or
`f⁻¹` will do. -/
theorem exists_absVal_lt_one_of_isFunctionFieldIn (hK : Monomialization.IsFunctionFieldIn K) :
    ∃ r : K, r ≠ 0 ∧ absVal (r : HahnSeries ℝ κ) < 1 := by
  obtain ⟨f, hf, h0, h1⟩ := hK.2
  have hf0 : (⟨f, hf⟩ : K) ≠ 0 := fun h => h0 (by
    rw [show f = 0 from congrArg Subtype.val h, map_zero])
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨⟨f, hf⟩, hf0, h⟩
  · refine ⟨(⟨f, hf⟩ : K)⁻¹, inv_ne_zero hf0, ?_⟩
    rw [IntermediateField.coe_inv, map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

/-- **The transcendence degree of the henselization.** If `K` is finitely generated over `k`, then
for every finite tuple `a` the henselization `K(a)^h` has countable transcendence degree over `k`:
`K(a)^h` is algebraic over `K(a)`, and `K(a)` is generated over `K` by finitely many elements. -/
theorem trdeg_henselizationField_adjoinTuple_le (hK : K.FG) (a : Fin N → HahnSeries ℝ κ) :
    Algebra.trdeg k (henselizationField (adjoinTuple K a)) ≤ ℵ₀ := by
  rw [Monomialization.trdeg_eq_of_isAlgebraic (le_henselizationField _)
    fun y hy => (mem_henselizationField.1 hy).1.isIntegral.isAlgebraic]
  exact trdeg_adjoinTuple_le_aleph0 (Monomialization.trdeg_lt_aleph0_of_fg hK).le a

/-- **The algebraic matroid of `κ`.** If `trdeg_k κ` is uncountable, then the algebraic matroid of
`κ` over `k` does not have finite rank. -/
theorem not_isRkFinite_matroid (h₀ : ℵ₀ < Algebra.trdeg k κ) :
    ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ := by
  rw [← AlgebraicIndependent.matroid_e k κ, Matroid.isRkFinite_ground_iff_rankFinite,
    Matroid.rankFinite_iff_cRank_lt_aleph0, AlgebraicIndependent.matroid_cRank_eq]
  exact not_lt.2 h₀.le

/-- **Gauss tuples of radius `1` are Gauss points.** If `a` is a Gauss tuple of radius `1` over
`K`, then `|G(a)|` is the largest absolute value of a coefficient of `G` for every polynomial `G`
over `K`, so no coefficient of `G` is larger than `|G(a)|`. -/
theorem _root_.Singularity.Charts.IsGaussTuple.isGaussPoint {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple K a 1) :
    LargeField.IsGaussPoint absVal K.toSubfield a := by
  classical
  intro G I
  let φ : K.toSubfield →+* K :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hc : ∀ d, (((G.map φ).coeff d : K) : HahnSeries ℝ κ) = (G.coeff d : HahnSeries ℝ κ) :=
    fun d => by rw [MvPolynomial.coeff_map]; rfl
  have hP : MvPolynomial.aeval a (G.map φ) = MvPolynomial.aeval a G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
    exact congrArg (fun f => MvPolynomial.eval₂ f a G) (RingHom.ext fun _ => rfl)
  by_cases hI : G.coeff I = 0
  · simp [hI]
  have hmem : I ∈ (G.map φ).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact (map_eq_zero φ).not.2 hI
  rw [← hP, ha (G.map φ)]
  refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun d => absVal
    (((G.map φ).coeff d : K) : HahnSeries ℝ κ) * d.prod fun i e => (1 : Fin N → ℝ≥0) i ^ e) hmem)
  simp only [hc, Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]

end Singularity.Charts.Letter
