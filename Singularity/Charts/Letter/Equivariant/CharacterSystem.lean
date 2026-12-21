/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Singularity.Charts.Letter.Additive.Defs

/-!
# Normalized character systems

Block B3.5b of round R1 of Statement C (issue #1435). Block B3.4a gives, for each legal move,
`e` characters `ψ l` of `Fin e ⊕ Fin e → κ`, with coefficients in a subfield `L`, of degree at
most `D₀`, whose coefficients of index `D₀` are the `p ^ D₀`-th powers of the entries of two
invertible matrices, one for each block. The equivariant flow letter wants one degree `D` for all
moves, and the right block of index `D` equal to the identity.

Raising a p-polynomial of degree at most `D₀` to the power `p ^ (D - D₀)` gives a p-polynomial of
degree at most `D`, with the coefficients raised to the same power and moved up by `D - D₀`. The
zero locus is the same, and the matrices of index `D` are again `p ^ D`-th powers. Multiplying the
system by the inverse of the right matrix then gives the identity there, keeps the zero locus,
and keeps the coefficients in `L`.

## Main results

* `additivePolyEval_eq_sum_fin`: a p-polynomial of degree at most `D` is a sum over its first
  `D + 1` coefficients.
* `exists_normalized_characterSystem`: the normalized coefficient array.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Polynomial

variable (p : ℕ) {κ : Type*} [Field κ]

/-- A p-polynomial of degree at most `D` is the sum over the indices below `D + 1`. -/
theorem additivePolyEval_eq_sum_range {D : ℕ} {a : κ[X]} (ha : a.natDegree ≤ D) (x : κ) :
    additivePolyEval p a x = ∑ d ∈ Finset.range (D + 1), a.coeff d * x ^ p ^ d :=
  a.sum_over_range' (f := fun d c => c * x ^ p ^ d) (fun _ => zero_mul _) _ (Nat.lt_succ_of_le ha)

/-- A p-polynomial of degree at most `D` is the sum over its first `D + 1` coefficients. -/
theorem additivePolyEval_eq_sum_fin {D : ℕ} {a : κ[X]} (ha : a.natDegree ≤ D) (x : κ) :
    additivePolyEval p a x = ∑ d : Fin (D + 1), a.coeff d * x ^ p ^ (d : ℕ) := by
  rw [additivePolyEval_eq_sum_range p ha,
    Fin.sum_univ_eq_sum_range (fun d => a.coeff d * x ^ p ^ d)]

variable [Fact p.Prime] [CharP κ p]

/-- Raising a p-polynomial of degree at most `D₀` to the power `p ^ (D - D₀)`: the coefficients
are raised to that power and moved up by `D - D₀`. -/
theorem sum_shift_eq_pow {D₀ D : ℕ} (hD : D₀ ≤ D) {a : κ[X]} (ha : a.natDegree ≤ D₀) (x : κ) :
    ∑ d : Fin (D + 1), (if D - D₀ ≤ (d : ℕ) then a.coeff (d - (D - D₀)) ^ p ^ (D - D₀) else 0) *
      x ^ p ^ (d : ℕ) = additivePolyEval p a x ^ p ^ (D - D₀) := by
  set m := D - D₀
  rw [Fin.sum_univ_eq_sum_range
    (fun d => (if m ≤ d then a.coeff (d - m) ^ p ^ m else 0) * x ^ p ^ d),
    show D + 1 = m + (D₀ + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun d hd => by
      rw [ite_eq_right (not_le.2 (Finset.mem_range.1 hd)), zero_mul],
    zero_add, additivePolyEval_eq_sum_range p ha, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ite_eq_left (Nat.le_add_right m d), Nat.add_sub_cancel_left, mul_pow, ← pow_mul, ← pow_add,
    add_comm]

/-- **Normalized character systems.** Let `ψ` be `e` characters of `Fin e ⊕ Fin e → κ` with
coefficients in `L` and of degree at most `D₀`, whose coefficients of index `D₀` are the
`p ^ D₀`-th powers of the entries of invertible matrices `A` on the left block and `B` on the
right block. For every `D ≥ D₀` there is an array `cb` of coefficients in `L` of the p-polynomials
`∑_d cb l j d X ^ p ^ d`, equal to the identity on the right block at index `D` and invertible on
the left block there, with the same common zero locus as `ψ`. -/
theorem exists_normalized_characterSystem {L : Subfield κ} {e D₀ D : ℕ} (hD : D₀ ≤ D)
    (ψ : Fin e → Fin e ⊕ Fin e → κ[X]) (A B : Matrix (Fin e) (Fin e) κ)
    (hψL : ∀ l j, CoeffsMem (L : Set κ) (ψ l j)) (hA : IsUnit A) (hB : IsUnit B)
    (hdeg : ∀ l j, (ψ l j).natDegree ≤ D₀)
    (htop : ∀ l j, (ψ l (.inl j)).coeff D₀ = A l j ^ p ^ D₀ ∧
      (ψ l (.inr j)).coeff D₀ = B l j ^ p ^ D₀) :
    ∃ cb : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → κ, (∀ l j d, cb l j d ∈ L) ∧
      (∀ l j, cb l (.inr j) (Fin.last D) = if l = j then 1 else 0) ∧
      IsUnit (Matrix.of fun l j => cb l (.inl j) (Fin.last D)) ∧
      ∀ z : Fin e ⊕ Fin e → κ, (∀ l, characterEval p (ψ l) z = 0) ↔
        ∀ l, ∑ j, ∑ d : Fin (D + 1), cb l j d * z j ^ p ^ (d : ℕ) = 0 := by
  classical
  set m := D - D₀ with hm
  -- The system raised to the power `p ^ m`, of degree at most `D`.
  set c₁ : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → κ := fun l j d =>
    if m ≤ (d : ℕ) then (ψ l j).coeff (d - m) ^ p ^ m else 0 with hc₁
  have hc₁L (l j d) : c₁ l j d ∈ L := by
    simp only [hc₁]
    split_ifs
    exacts [pow_mem (hψL l j _) _, zero_mem L]
  have hc₁top (l j) (x : κ) (hx : (ψ l j).coeff D₀ = x ^ p ^ D₀) :
      c₁ l j (Fin.last D) = x ^ p ^ D := by
    simp only [hc₁, Fin.val_last, ite_eq_left (Nat.sub_le D D₀), hm, Nat.sub_sub_self hD, hx,
      ← pow_mul, ← pow_add, Nat.add_sub_cancel' hD]
  have hE (l) (z : Fin e ⊕ Fin e → κ) : ∑ j, ∑ d : Fin (D + 1), c₁ l j d * z j ^ p ^ (d : ℕ) =
      characterEval p (ψ l) z ^ p ^ m := by
    rw [characterEval, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun j _ => sum_shift_eq_pow p hD (hdeg l j) (z j)
  -- The matrices at index `D` are `p ^ D`-th powers, hence invertible.
  set M : Matrix (Fin e) (Fin e) κ := Matrix.of fun l j => c₁ l (.inr j) (Fin.last D) with hM
  have hpow {C : Matrix (Fin e) (Fin e) κ} (hC : IsUnit C) :
      IsUnit (Matrix.of fun l j => C l j ^ p ^ D) := by
    convert hC.map (iterateFrobenius κ p D).mapMatrix
    exact Matrix.ext fun _ _ => rfl
  have hMu : IsUnit M := by
    convert hpow hB using 1
    exact Matrix.ext fun l j => hc₁top l (.inr j) _ (htop l j).2
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hMu
  -- The inverse of `M` has entries in `L`.
  have hMinv (l k) : M⁻¹ l k ∈ L := by
    set ML : Matrix (Fin e) (Fin e) L := Matrix.of fun l j => ⟨M l j, hc₁L _ _ _⟩
    have h : M = L.subtype.mapMatrix ML := Matrix.ext fun _ _ => rfl
    rw [h, Matrix.inv_def, ← RingHom.map_adjugate, ← RingHom.map_det, Ring.inverse_eq_inv',
      ← map_inv₀, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
      ← map_mul]
    exact (ML.det⁻¹ * ML.adjugate l k).2
  refine ⟨fun l j d => ∑ k, M⁻¹ l k * c₁ k j d,
    fun l j d => sum_mem fun k _ => mul_mem (hMinv l k) (hc₁L k j d), fun l j => ?_, ?_,
    fun z => ?_⟩
  · have h := congrFun (congrFun (Matrix.nonsing_inv_mul M hdet) l) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  · have h : (Matrix.of fun l j => ∑ k, M⁻¹ l k * c₁ k (.inl j) (Fin.last D)) =
        M⁻¹ * Matrix.of fun l j => A l j ^ p ^ D :=
      Matrix.ext fun l j => by
        simp only [Matrix.of_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [hc₁top k (.inl j) _ (htop k j).1]
    rw [h]
    exact (Matrix.isUnit_nonsing_inv_iff.2 hMu).mul (hpow hA)
  · have hsum (l) : ∑ j, ∑ d : Fin (D + 1), (∑ k, M⁻¹ l k * c₁ k j d) * z j ^ p ^ (d : ℕ) =
        M⁻¹.mulVec (fun k => characterEval p (ψ k) z ^ p ^ m) l := by
      simp only [Matrix.mulVec, dotProduct, ← hE, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
    have hp : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    simp only [hsum]
    constructor
    · intro h l
      simp only [h, ne_eq, hp, not_false_eq_true, zero_pow]
      exact congrFun (Matrix.mulVec_zero M⁻¹) l
    · intro h l
      have h0 : M⁻¹.mulVec (fun k => characterEval p (ψ k) z ^ p ^ m) = 0 := funext h
      have h1 := congrFun (congrArg M.mulVec h0) l
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact pow_eq_zero_iff hp |>.1 h1

end Singularity.Charts.Letter
