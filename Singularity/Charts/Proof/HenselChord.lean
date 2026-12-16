/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselSystemValues

/-!
# Chord iteration for square systems over a ring

Let `G` be a square system over a commutative ring `B` with an ideal `J`, with `G(y₀) ≡ 0` and
Jacobian matrix `≡ 1` at `y₀` modulo `J`. The chord iteration `Y_{n+1} = Y_n - G(Y_n)` from
`Y_0 = y₀` stays congruent to `y₀`, has `G(Y_n) ∈ J^{n+1}`, and its steps lie in `J^{n+1}`.

Every Hensel system can be brought into this shape: multiplying the equations by `w · adj(M)`,
with `M` the Jacobian matrix at `y₀` and `w` an inverse of `det M` modulo `I`, gives a system with
the same `y₀` whose Jacobian matrix at `y₀` is `≡ 1` modulo `I`. Over an admissible point the two
systems have the same solutions.

## Main statements

* `Charts.exists_chord_seq`: the chord iteration.
* `Charts.HenselSystem.normalize`: the normalized system, with
  `Charts.HenselSystem.pderiv_normalize_sub_mem` (Jacobian matrix `≡ 1`) and
  `Charts.HenselSystem.isSolution_normalize_iff` (same solutions).

## The proofs

The step is a first order divided difference (`exists_eval₂_sub_eval₂_eq_sum`): with
`d = Y_{n+1} - Y_n = -G(Y_n) ∈ J^{n+1}`, `G_i(Y_{n+1}) = G_i(Y_n) + ∑ h_j d_j` with
`h_j ≡ δ_ij` modulo `J`, so `G_i(Y_{n+1}) = -∑ (h_j - δ_ij) G_j(Y_n) ∈ J · J^{n+1}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts

section Chord

variable {B : Type*} [CommRing B] {m : ℕ}

/-- The chord iteration `Y_{n+1} = Y_n - G(Y_n)` from `Y_0 = y₀`. -/
private noncomputable def chordSeq (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) :
    ℕ → Fin m → B
  | 0 => y₀
  | n + 1 => fun i => chordSeq G y₀ n i - aeval (chordSeq G y₀ n) (G i)

/-- Points that agree modulo `J` have values that agree modulo `J`. -/
private theorem aeval_sub_aeval_mem (J : Ideal B) {x x₀ : Fin m → B} (hx : ∀ k, x k - x₀ k ∈ J)
    (g : MvPolynomial (Fin m) B) : aeval x g - aeval x₀ g ∈ J := by
  obtain ⟨h, heq, -⟩ := exists_eval₂_sub_eval₂_eq_sum (algebraMap B B) x x₀ g
  rw [aeval_def, aeval_def, heq]
  exact sum_mem fun j _ => J.mul_mem_left _ (hx j)

/-- **Chord iteration.** Over a commutative ring `B` with an ideal `J`, let `G` be a square system
with `G(y₀) ≡ 0` and Jacobian matrix `≡ 1` at `y₀` modulo `J`. The iteration `Y_{n+1} = Y_n - G(Y_n)`
from `Y_0 = y₀` has `Y_n ≡ y₀` mod `J`, `G(Y_n) ∈ J^{n+1}` and `Y_{n+1} - Y_n ∈ J^{n+1}`. -/
theorem exists_chord_seq (J : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B)
    (hG : ∀ i, aeval y₀ (G i) ∈ J)
    (hD : ∀ i j, aeval y₀ (pderiv j (G i)) - (if i = j then 1 else 0) ∈ J) :
    ∃ Y : ℕ → Fin m → B, Y 0 = y₀ ∧ ∀ n,
      (∀ i, Y n i - y₀ i ∈ J) ∧ (∀ i, aeval (Y n) (G i) ∈ J ^ (n + 1)) ∧
        ∀ i, Y (n + 1) i - Y n i ∈ J ^ (n + 1) := by
  set Y := chordSeq G y₀ with hYdef
  have hd : ∀ n j, Y (n + 1) j - Y n j = -aeval (Y n) (G j) := fun n j => by
    simp only [hYdef, chordSeq, sub_sub_cancel_left]
  have key : ∀ n, (∀ i, Y n i - y₀ i ∈ J) ∧ ∀ i, aeval (Y n) (G i) ∈ J ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [hYdef, chordSeq, sub_self, zero_mem]
      · simpa only [hYdef, chordSeq, zero_add, pow_one] using hG i
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have hstep : ∀ k, Y (n + 1) k - Y n k ∈ J ^ (n + 1) := fun k => by
        rw [hd]
        exact neg_mem (h2 k)
      have hJ : ∀ k, Y (n + 1) k - Y n k ∈ J := fun k =>
        Ideal.pow_le_self (Nat.succ_ne_zero n) (hstep k)
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [← sub_add_sub_cancel]
        exact J.add_mem (hJ i) (h1 i)
      obtain ⟨h, heq, hh⟩ := exists_eval₂_sub_eval₂_eq_sum (algebraMap B B) (Y (n + 1)) (Y n) (G i)
      have hspan : Ideal.span (Set.range fun k => Y (n + 1) k - Y n k) ≤ J :=
        Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hJ k)
      have ht : ∀ j, h j - (if i = j then 1 else 0) ∈ J := fun j => by
        have := J.add_mem (J.add_mem (hspan (hh j))
          (aeval_sub_aeval_mem J h1 (pderiv j (G i)))) (hD i j)
        rw [← aeval_def] at this
        convert this using 1
        ring
      have hs : ∑ j, (if i = j then (1 : B) else 0) * aeval (Y n) (G j) = aeval (Y n) (G i) := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have e : aeval (Y (n + 1)) (G i) =
          -∑ j, (h j - if i = j then 1 else 0) * aeval (Y n) (G j) := by
        rw [← aeval_def, ← aeval_def] at heq
        simp only [hd, mul_neg, Finset.sum_neg_distrib] at heq
        simp only [sub_mul, Finset.sum_sub_distrib, hs]
        linear_combination heq
      rw [e, pow_succ']
      exact neg_mem (sum_mem fun j _ => Ideal.mul_mem_mul (ht j) (h2 j))
  refine ⟨Y, rfl, fun n => ⟨(key n).1, (key n).2, fun i => ?_⟩⟩
  rw [hd]
  exact neg_mem ((key n).2 i)

end Chord

namespace HenselSystem

variable {A : Type u} [CommRing A] {I : Ideal A} (p : HenselSystem A I)

/-- The Jacobian matrix of `p` at `y₀`. -/
private noncomputable def jacAt : Matrix (Fin p.m) (Fin p.m) A :=
  Matrix.of fun i j => aeval p.y₀ (pderiv j (p.G i))

private theorem aeval_jacobianDet : aeval p.y₀ (jacobianDet p.G) = (jacAt p).det := by
  rw [jacobianDet, AlgHom.map_det]
  rfl

private theorem det_mul_choose_sub_mem : (jacAt p).det * Classical.choose p.hJ - 1 ∈ I := by
  rw [← aeval_jacobianDet]
  exact Classical.choose_spec p.hJ

/-- The equations multiplied by `w · adj(D G(y₀))`, `w` an inverse of the Jacobian determinant
mod `I` (chosen by `Classical.choose p.hJ`). -/
noncomputable def normalizeG : Fin p.m → MvPolynomial (Fin p.m) A :=
  fun i => ∑ k, C (Classical.choose p.hJ * (jacAt p).adjugate i k) * p.G k

theorem normalizeG_hG (i : Fin p.m) : aeval p.y₀ (p.normalizeG i) ∈ I := by
  simp only [normalizeG, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply]
  exact sum_mem fun k _ => I.mul_mem_left _ (p.hG k)

private theorem aeval_pderiv_normalizeG (i j : Fin p.m) :
    aeval p.y₀ (pderiv j (p.normalizeG i)) =
      Classical.choose p.hJ * (jacAt p).det * if i = j then 1 else 0 := by
  have hk := congrFun (congrFun (Matrix.adjugate_mul (jacAt p)) i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hk
  simp only [normalizeG, map_sum]
  rw [mul_assoc, ← hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_C_mul, map_mul, aeval_C, Algebra.algebraMap_self_apply]
  simp only [jacAt, Matrix.of_apply]
  ring

private theorem pderiv_normalizeG_sub_mem (i j : Fin p.m) :
    aeval p.y₀ (pderiv j (p.normalizeG i)) - (if i = j then 1 else 0) ∈ I := by
  rw [aeval_pderiv_normalizeG]
  convert I.mul_mem_right (if i = j then (1 : A) else 0) (det_mul_choose_sub_mem p) using 1
  ring

theorem normalizeG_hJ : ∃ w, aeval p.y₀ (jacobianDet p.normalizeG) * w - 1 ∈ I := by
  refine ⟨1, ?_⟩
  rw [mul_one, ← Ideal.Quotient.eq, map_one, jacobianDet, AlgHom.map_det, RingHom.map_det]
  have h1 : (Ideal.Quotient.mk I).mapMatrix
      ((aeval p.y₀).mapMatrix (Matrix.of fun i j => pderiv j (p.normalizeG i))) = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.one_apply, Ideal.Quotient.eq.2 (pderiv_normalizeG_sub_mem p i j)]
    split_ifs <;> simp
  rw [h1, Matrix.det_one]

/-- The normalized system: same `m` and `y₀`, equations `normalizeG`. Its Jacobian matrix at `y₀`
is `≡ 1` mod `I`. -/
noncomputable def normalize : HenselSystem A I :=
  ⟨p.m, p.normalizeG, p.y₀, p.normalizeG_hG, p.normalizeG_hJ⟩

theorem pderiv_normalize_sub_mem (i j : Fin p.m) :
    aeval p.y₀ (pderiv j (p.normalize.G i)) - (if i = j then 1 else 0) ∈ I :=
  pderiv_normalizeG_sub_mem p i j

variable {κ : Type u} [Field κ]

/-- Normalizing keeps the solutions at admissible points. -/
theorem isSolution_normalize_iff {π : A →+* HahnSeries ℝ κ} (hπ : IsAdmissiblePoint I π)
    {y : Fin p.m → HahnSeries ℝ κ} : p.normalize.IsSolution π y ↔ p.IsSolution π y := by
  set w := Classical.choose p.hJ
  set M := jacAt p
  have hev : ∀ i, eval₂ π y (p.normalizeG i) = ∑ k, π (w * M.adjugate i k) * eval₂ π y (p.G k) :=
    fun i => by
      change eval₂Hom π y _ = ∑ k, π _ * eval₂Hom π y _
      simp only [normalizeG, map_sum, map_mul, eval₂Hom_C]
      rfl
  have hu : π (w * M.det) ≠ 0 := fun h0 => by
    have h := hπ.2 _ (det_mul_choose_sub_mem p)
    rw [map_sub, map_one, mul_comm, h0, zero_sub, Valuation.map_neg, map_one] at h
    exact lt_irrefl _ h
  refine and_congr_left' ⟨fun h l => ?_, fun h => ?_⟩
  · have key : ∀ k, ∑ i, π (M l i) * (π (w * M.adjugate i k) * eval₂ π y (p.G k)) =
        π w * π (M.det * if l = k then 1 else 0) * eval₂ π y (p.G k) := fun k => by
      have hk := congrFun (congrFun (Matrix.mul_adjugate M) l) k
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hk
      rw [← hk, map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]; ring
    have h0 : ∑ i, π (M l i) * eval₂ π y (p.normalizeG i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [show eval₂ π y (p.normalizeG i) = 0 from h i, mul_zero]
    simp only [hev, Finset.mul_sum] at h0
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => key k,
      Finset.sum_eq_single l (fun k _ hk => by simp [Ne.symm hk]) (by simp)] at h0
    simp only [ite_true, mul_one, ← map_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hu
  · show ∀ i : Fin p.m, eval₂ π y (p.normalizeG i) = 0
    intro i
    rw [hev]
    simp [h]

end HenselSystem

end Singularity.Charts
