/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.LargeClosure
import Singularity.Charts.Letter.Equivariant.Constants
import Singularity.Charts.Letter.Equivariant.Points
import Singularity.Charts.Letter.PushClauses

/-!
# The integral lift of a normalized character system

Block B3.5b of round R1 of Statement C (issue #1435). Let `a` be a Gauss tuple of radius `1` over
`K`, and `y₀` the class of the inclusion of `K` in a move system attached to Gauss families. The
residues of `a` are legal at `y₀`, and the coefficients of the characters of a legal move at `y₀`
lie in the residues of the unit ball of `K(a)`. A normalized coefficient array over `κ` with
entries there lifts to a coefficient family over `K(a)` that is bounded and normalized at the top
degree, and the small zero locus of its twist system reduces into the zero locus of the array.
The integer constants of `ω` take values in `k(ω)` and are read at a point as coefficients of
index `0`.

## Main results

* `defField_sup_le_residueSubfield`: the coefficient field at `y₀` lies in the residues of `K(a)`.
* `exists_integralLift`: the lift of a normalized array to a bounded normalized family.
* `isLegal_residue_of_isGaussTuple`: the residues of `a` are legal at `y₀`.
* `ratFuncEval_mem_adjoin` and `coeff_zero_ratFuncEval`: the integer constants of `ω`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set MvPolynomial

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-! ### The integral lift -/

/-- **EQ4.7.** Let `cb` be a coefficient array over `κ` with entries in a subfield `L` of the
residues of the unit ball of `K(a)`, with the identity as its right block of index `D` and an
invertible left block there. Then `cb` lifts to a coefficient family `c` over `K(a)` that is
bounded and normalized at the top degree, and the residues of a point of the closed unit polydisc
where every twist polynomial of `c` is small are a zero of the system of `cb`. -/
theorem exists_integralLift {L : Subfield κ}
    (hL : L ≤ Charts.residueSubfield (adjoinTuple K a).toSubfield) (p : ℕ) {e D : ℕ}
    (cb : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → κ) (hcb : ∀ l j d, cb l j d ∈ L)
    (hinr : ∀ l j, cb l (.inr j) (Fin.last D) = if l = j then 1 else 0)
    (hinl : IsUnit (Matrix.of fun l j => cb l (.inl j) (Fin.last D))) :
    ∃ c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ, IsLetterCharacterBound K a D c ∧
      ∀ z : Fin e ⊕ Fin e → HahnSeries ℝ κ, (∀ j, absVal (z j) ≤ 1) →
        (∀ l, absVal (eval z (twistPoly p c l)) < 1) →
          ∀ l, ∑ j, ∑ d : Fin (D + 1), cb l j d * residue (z j) ^ p ^ (d : ℕ) = 0 := by
  classical
  have hr1 : residue (1 : HahnSeries ℝ κ) = 1 := by simpa using residue_C (1 : κ)
  have hr0 : residue (0 : HahnSeries ℝ κ) = 0 := by simpa using residue_C (0 : κ)
  choose g hgK hg1 hgr using fun l j d => Charts.mem_residueSubfield.1 (hL (hcb l j d))
  -- Lift every entry, taking exactly `1` and `0` in the right block of index `D`.
  obtain ⟨c, hval, hc⟩ : ∃ c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ,
      (∀ l j, c l (.inr j) (Fin.last D) = if l = j then 1 else 0) ∧
      ∀ l j d, (c l j d ∈ adjoinTuple K a ∧ absVal (c l j d) ≤ 1) ∧
        residue (c l j d) = cb l j d := by
    refine ⟨fun l => Sum.elim (fun j d => g l (.inl j) d) fun j d =>
      if d = Fin.last D then if l = j then 1 else 0 else g l (.inr j) d, fun l j => by simp, ?_⟩
    rintro l (j | j) d
    · exact ⟨⟨hgK l _ d, hg1 l _ d⟩, hgr l _ d⟩
    by_cases hd : d = Fin.last D
    · subst hd
      rw [hinr]
      by_cases hlj : l = j
      · subst hlj
        simp [hr1]
      · simp [hlj, hr0]
    · simp only [Sum.elim_inr, hd, ↓reduceIte]
      exact ⟨⟨hgK l _ d, hg1 l _ d⟩, hgr l _ d⟩
  -- The same family in the valuation ring of `Ω`.
  let cI : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → (absVal (κ := κ)).integer :=
    fun l j d => ⟨c l j d, (Valuation.mem_integer_iff _ _).2 (hc l j d).1.2⟩
  refine ⟨c, ⟨fun l j d => (hc l j d).1, hval, ?_⟩, ?_⟩
  · -- The determinant has residue the determinant of the left block of `cb`, which is not `0`.
    let M := Matrix.of fun l j => cI l (.inl j) (Fin.last D)
    have hdet : (M.det : HahnSeries ℝ κ) =
        (Matrix.of fun l j => c l (.inl j) (Fin.last D)).det :=
      (RingHom.map_det (absVal (κ := κ)).integer.subtype M).trans
        (congrArg Matrix.det (Matrix.ext fun _ _ => rfl))
    have hres : residueRingHom M.det ≠ 0 := by
      rw [RingHom.map_det, show residueRingHom.mapMatrix M =
        Matrix.of fun l j => cb l (.inl j) (Fin.last D) from
          Matrix.ext fun l j => (hc l (.inl j) _).2]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hinl).ne_zero
    rw [← hdet]
    exact le_antisymm ((Valuation.mem_integer_iff _ _).1 M.det.2)
      (not_lt.1 fun h => hres (residueRingHom_eq_zero_iff.2 h))
  · -- Reduce the value of each twist polynomial in the valuation ring.
    intro z hz hev l
    let zI : Fin e ⊕ Fin e → (absVal (κ := κ)).integer :=
      fun j => ⟨z j, (Valuation.mem_integer_iff _ _).2 (hz j)⟩
    let s : (absVal (κ := κ)).integer := ∑ j, ∑ d : Fin (D + 1), cI l j d * zI j ^ p ^ (d : ℕ)
    have hs : (s : HahnSeries ℝ κ) = eval z (twistPoly p c l) := by
      simp only [s, twistPoly, map_sum, map_mul, map_pow, eval_C, eval_X]
      push_cast
      rfl
    have h0 : residueRingHom s = 0 := residueRingHom_eq_zero_iff.2 (by rw [hs]; exact hev l)
    refine Eq.trans ?_ h0
    simp only [s, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← (hc l j d).2]
    rfl

/-! ### The base class of an attached system -/

variable {I : Type*} {n : ℕ} {E : I → IntermediateField k (HahnSeries ℝ κ)}
  {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

/-- **EQ4.4.** At the class of the inclusion of `K`, the defining field and the residues of a
tuple `a` of the closed unit polydisc generate a field inside the residues of the unit ball of
`K(a)`. -/
theorem defField_sup_le_residueSubfield (hS : IsAttachedSystem T S)
    (ha : ∀ j, absVal (a j) ≤ 1) :
    (S.defField (S.grade (mkPointClassOver (⟨K.val, fun _ => rfl⟩ : pointsOver K))) ⊔
        IntermediateField.adjoin k (range fun j => residue (a j))).toSubfield ≤
      Charts.residueSubfield (adjoinTuple K a).toSubfield := by
  have hk : ∀ c, algebraMap k κ c ∈ Charts.residueSubfield (adjoinTuple K a).toSubfield :=
    fun c => Charts.mem_residueSubfield.2 ⟨algebraMap k (HahnSeries ℝ κ) c,
      (adjoinTuple K a).algebraMap_mem c, by
        rw [HahnSeries.algebraMap_apply]
        exact absVal_C_le_one _, by rw [HahnSeries.algebraMap_apply, residue_C]⟩
  have hle : S.defField (S.grade (mkPointClassOver (⟨K.val, fun _ => rfl⟩ : pointsOver K))) ⊔
      IntermediateField.adjoin k (range fun j => residue (a j)) ≤
        (Charts.residueSubfield (adjoinTuple K a).toSubfield).toIntermediateField hk := by
    refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · rw [← SetLike.mem_coe, hS.2.1] at hx
      obtain ⟨f, hf1, rfl⟩ := hx
      exact Charts.mem_residueSubfield.2
        ⟨f, IntermediateField.subset_adjoin k _ (Or.inl f.2), hf1, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact Charts.mem_residueSubfield.2
        ⟨a j, IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩), ha j, rfl⟩
  exact fun x hx => hle hx

/-- **EQ4.8.** The residues of a Gauss tuple `a` of radius `1` over `K` are legal at the class of
the inclusion of `K`. -/
theorem isLegal_residue_of_isGaussTuple (hS : IsAttachedSystem T S) (ha : IsGaussTuple K a 1) :
    S.IsLegal (mkPointClassOver (⟨K.val, fun _ => rfl⟩ : pointsOver K))
      fun j => residue (a j) := by
  classical
  have hD : IntermediateField.adjoin k (residueFieldImage K.val) =
      S.defField (S.grade (mkPointClassOver (⟨K.val, fun _ => rfl⟩ : pointsOver K))) := by
    rw [← hS.2.1 ⟨K.val, fun _ => rfl⟩]
    exact IntermediateField.adjoin_self k _
  have h := algebraicIndependent_residue_of_forall_le K.val ha.absVal_le_one
    fun s g m hm => by
      have h := ha.absVal_coeff_le (∑ d ∈ s, monomial d (g d)) m
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', hm, ↓reduceIte, map_sum,
        aeval_monomial] at h
      exact h
  rwa [hD] at h

/-! ### The integer constants of `ω` -/

section Eval

variable {ω : K}
    (hω : ∀ g : Polynomial k, g ≠ 0 → absVal ((Polynomial.aeval ω g : K) : HahnSeries ℝ κ) = 1)

/-- **EQ4.9.** The integer constants of `ω` lie in `k(ω)`. -/
theorem ratFuncEval_mem_adjoin (r : RatFunc k) :
    ratFuncEval hω r ∈ IntermediateField.adjoin k ({ω} : Set K) := by
  rw [ratFuncEval_apply]
  exact (IntermediateField.adjoin k ({ω} : Set K)).div_mem
    (IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k ω))
    (IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k ω))

/-- **EQ4.9.** At a point `P` over `k`, the coefficient of index `0` of the value of an integer
constant is the constant at the class of `P`. -/
theorem coeff_zero_ratFuncEval (hS : IsAttachedSystem T S) (P : pointsOver K) (r : RatFunc k) :
    (P.1 (ratFuncEval hω r)).coeff 0 = (ratFuncToDefField hω hS (mkPointClassOver P) r : κ) :=
  (coe_ratFuncToDefField_of_grade_eq hω hS P rfl r).symm

end Eval

end Singularity.Charts.Letter
