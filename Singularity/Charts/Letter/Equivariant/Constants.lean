/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Singularity.Charts.Letter.Equivariant.Points
import Singularity.Charts.Letter.Flow.Defs
import Singularity.Charts.Letter.Spec.ClassMap

/-!
# Integer constants from a transcendental unit

Block B3.5b of round R1 of Statement C (issue #1435). Let `ω ∈ K` be such that every non-zero
polynomial over `k` takes a value of absolute value `1` at `ω`. Then `ω` is transcendental over
`k`, and `X ↦ ω` extends to a map from the rational functions over `k` into the unit ball of `K`.
Taking residues at a point of a class `y` gives a map into the defining field at `y` of a move
system attached to Gauss families. These maps are the integer constants of block B3.4a: they do
not depend on the point of the class and move with the isometric automorphisms.

## Main definitions

* `ratFuncEval`: the map `RatFunc k → K` sending `X` to `ω`.
* `ratFuncResidue`: its residue at a point over `k`.
* `ratFuncToDefField`: the residue at a point of a class, as a map into the defining field.
* `residueAtClass`: the residue of `ω` at a class.

## Main results

* `absVal_ratFuncEval_le_one` and `absVal_ratFuncEval`: the values lie in the unit ball, and the
  non-zero ones are units.
* `coe_ratFuncToDefField_of_grade_eq`: any point with the graded data of the class gives the same
  residues.
* `constantsCompatible_ratFuncToDefField`: the maps are compatible constants for the system.
* `aeval_residueAtClass_ne_zero`: the residue of `ω` at a class is transcendental over `k`.
* The rational functions over a field form an infinite type.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Letter

/-- The rational functions over a field are infinite: they contain the polynomials. -/
instance instInfiniteRatFunc {F : Type*} [Field F] : Infinite (RatFunc F) :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) (RatFunc F))

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### Evaluation at a unit transcendental over `k` -/

section Eval

variable {ω : K}
    (hω : ∀ g : Polynomial k, g ≠ 0 → absVal ((Polynomial.aeval ω g : K) : HahnSeries ℝ κ) = 1)

include hω in
theorem aeval_ne_zero_of_absVal_eq_one {g : Polynomial k} (hg : g ≠ 0) :
    Polynomial.aeval ω g ≠ 0 := by
  intro h
  have h1 := hω g hg
  rw [h] at h1
  simp at h1

/-- **EQ4.1.** The `k`-algebra map from the rational functions over `k` to `K` sending `X` to
`ω`. The denominators do not vanish at `ω` by `hω`. -/
noncomputable def ratFuncEval : RatFunc k →ₐ[k] K :=
  RatFunc.liftAlgHom (Polynomial.aeval ω) fun _ hg =>
    mem_nonZeroDivisors_of_ne_zero (aeval_ne_zero_of_absVal_eq_one hω (nonZeroDivisors.ne_zero hg))

theorem ratFuncEval_apply (r : RatFunc k) :
    ratFuncEval hω r = Polynomial.aeval ω r.num / Polynomial.aeval ω r.denom :=
  RatFunc.liftAlgHom_apply _ _ r

theorem ratFuncEval_X : ratFuncEval hω RatFunc.X = ω := by
  simp [ratFuncEval_apply, RatFunc.num_X, RatFunc.denom_X]

/-- A non-zero rational function takes a value of absolute value `1` at `ω`. -/
theorem absVal_ratFuncEval {r : RatFunc k} (hr : r ≠ 0) :
    absVal ((ratFuncEval hω r : K) : HahnSeries ℝ κ) = 1 := by
  rw [ratFuncEval_apply, IntermediateField.coe_div, map_div₀, hω _ (RatFunc.num_ne_zero hr),
    hω _ r.denom_ne_zero, div_one]

theorem absVal_ratFuncEval_le_one (r : RatFunc k) :
    absVal ((ratFuncEval hω r : K) : HahnSeries ℝ κ) ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · exact (absVal_ratFuncEval hω hr).le

/-- The residue of the values of `ratFuncEval` at a point over `k`. -/
noncomputable def ratFuncResidue {Q : K →ₐ[k] HahnSeries ℝ κ} (hQ : IsPt Q) :
    RatFunc k →ₐ[k] κ where
  toFun r := residue (Q (ratFuncEval hω r))
  map_one' := by
    rw [map_one, map_one]
    simpa using residue_C (1 : κ)
  map_mul' r s := by
    rw [map_mul, map_mul]
    exact residue_mul ((hQ _).trans_le (absVal_ratFuncEval_le_one hω r))
      ((hQ _).trans_le (absVal_ratFuncEval_le_one hω s))
  map_zero' := by
    rw [map_zero, map_zero]
    simpa using residue_C (0 : κ)
  map_add' r s := by rw [map_add, map_add, residue_add]
  commutes' c := by
    rw [AlgHom.commutes, AlgHom.commutes, HahnSeries.algebraMap_apply, residue_C]

theorem ratFuncResidue_apply {Q : K →ₐ[k] HahnSeries ℝ κ} (hQ : IsPt Q) (r : RatFunc k) :
    ratFuncResidue hω hQ r = residue (Q (ratFuncEval hω r)) :=
  rfl

/-- Points with the same leading terms give the same residues. -/
theorem ratFuncResidue_eq_of_sameGraded {P Q : K →ₐ[k] HahnSeries ℝ κ} (hP : IsPt P) (hQ : IsPt Q)
    (h : SameGraded P Q) (r : RatFunc k) : ratFuncResidue hω hQ r = ratFuncResidue hω hP r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [map_zero, map_zero]
  have h0 : ratFuncEval hω r ≠ 0 := (map_ne_zero _).2 hr
  exact residue_eq_of_absVal_sub_lt_one ((h _ h0).trans_le ((hP _).trans_le
    (absVal_ratFuncEval_le_one hω r)))

/-! ### The constants of an attached move system -/

variable {I : Type*} {N n : ℕ} {E : I → IntermediateField k (HahnSeries ℝ κ)}
  {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

include hω in
theorem ratFuncResidue_mem (hS : IsAttachedSystem T S) (P : pointsOver K) (r : RatFunc k) :
    ratFuncResidue hω (mem_pointsOver.1 P.2) r ∈ S.defField (S.grade (mkPointClassOver P)) := by
  rw [← SetLike.mem_coe, hS.2.1 P]
  exact ⟨ratFuncEval hω r, ((mem_pointsOver.1 P.2) _).trans_le (absVal_ratFuncEval_le_one hω r),
    rfl⟩

/-- **EQ4.3.** The integer constants at a class `y`: the residues at a point of `y`, in the
defining field at `y`. -/
noncomputable def ratFuncToDefField (hS : IsAttachedSystem T S) (y : PointClassOver K) :
    RatFunc k →ₐ[k] S.defField (S.grade y) where
  toFun r := ⟨ratFuncResidue hω (representative_mem_pointsOver y) r, by
    have h := ratFuncResidue_mem hω hS ⟨_, representative_mem_pointsOver y⟩ r
    rwa [mkPointClassOver_representative] at h⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' r s := Subtype.ext (map_mul _ r s)
  map_zero' := Subtype.ext (map_zero _)
  map_add' r s := Subtype.ext (map_add _ r s)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)

/-- Any point with the graded data of `y` computes the constants at `y`. -/
theorem coe_ratFuncToDefField_of_grade_eq (hS : IsAttachedSystem T S) {y : PointClassOver K}
    (P : pointsOver K) (hP : S.grade (mkPointClassOver P) = S.grade y) (r : RatFunc k) :
    (ratFuncToDefField hω hS y r : κ) = residue (P.1 (ratFuncEval hω r)) := by
  have hs : SameGraded (representative y) P.1 := by
    have h := (congrArg S.grade (mkPointClassOver_representative y)).trans hP.symm
    rw [hS.1, hS.1] at h
    exact IsoPoint.gcls_eq_gcls.1 (Subtype.ext_iff.1 h)
  exact (ratFuncResidue_eq_of_sameGraded hω (representative_mem_pointsOver y) P.2 hs r).symm

/-- The constants move with the isometric automorphisms: they are compatible constants for `S`
in the sense of block B3.4a. -/
theorem constantsCompatible_ratFuncToDefField (hS : IsAttachedSystem T S) :
    Words.ConstantsCompatible S fun y => (ratFuncToDefField hω hS y).toRingHom := by
  intro g y r
  have hg : S.grade (mkPointClassOver (smulPt g ⟨_, representative_mem_pointsOver y⟩)) =
      S.grade (g • y) := by
    rw [← smul_mkPointClassOver, mkPointClassOver_representative]
  refine (hS.2.2.2.1 g _ (((mem_pointsOver.1 (representative_mem_pointsOver y)) _).trans_le
    (absVal_ratFuncEval_le_one hω r))).trans ?_
  exact (coe_ratFuncToDefField_of_grade_eq hω hS _ hg r).symm

/-- **EQ4.2.** The residue of `ω` at the class `y`. -/
noncomputable def residueAtClass (hS : IsAttachedSystem T S) (y : PointClassOver K) :
    S.defField (S.grade y) :=
  ratFuncToDefField hω hS y RatFunc.X

theorem coe_residueAtClass_of_grade_eq (hS : IsAttachedSystem T S) {y : PointClassOver K}
    (P : pointsOver K) (hP : S.grade (mkPointClassOver P) = S.grade y) :
    (residueAtClass hω hS y : κ) = residue (P.1 ω) := by
  rw [residueAtClass, coe_ratFuncToDefField_of_grade_eq hω hS P hP, ratFuncEval_X]

/-- The residue of `ω` at a class is transcendental over `k`. -/
theorem aeval_residueAtClass_ne_zero (hS : IsAttachedSystem T S) (y : PointClassOver K)
    {g : Polynomial k} (hg : g ≠ 0) : Polynomial.aeval (residueAtClass hω hS y) g ≠ 0 := by
  rw [residueAtClass, Polynomial.aeval_algHom_apply, RatFunc.aeval_X_left_eq_algebraMap]
  refine (map_ne_zero (ratFuncToDefField hω hS y)).2 ?_
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2 hg

end Eval

end Singularity.Charts.Letter
