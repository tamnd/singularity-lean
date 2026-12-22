/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.AdjoinRoot

/-!
# Multiplication matrices modulo a monic polynomial

For a monic `g` of degree `n` over a commutative ring `R` and a polynomial `p`, `modMulMatrix n g p` is the matrix of
multiplication by `p` on `R[X] / (g)` in the basis `1, X, …, X ^ (n - 1)`: its column `j` holds the coefficients of
`p X ^ j mod g`. It is the left multiplication matrix of the class of `p` in the power basis of `AdjoinRoot g`
(`leftMulMatrix_powerBasis'_mk`), so by Cayley–Hamilton its characteristic polynomial vanishes at `p(t)` for every
root `t` of `g` in any commutative `R`-algebra (`eval₂_charpoly_modMulMatrix_eq_zero`). Reducing `g` commutes with
base change (`modMulMatrix_map`).

Over `R = A[X_1, …, X_e]`, if the coefficients of `g` have total degree at most `c`, division by `g` raises total
degrees by at most `c` for each unit of degree removed (`totalDegree_coeff_modByMonic_le`). So if the coefficients of
`p` have total degree at most `m` and `deg p < n`, every entry of the matrix has total degree at most `m + (n - 1) c`
(`totalDegree_modMulMatrix_le`).

The evaluation of polynomials over a subfield `K'` at a tuple `s` of a field, as a map into a subfield containing `K'`
and `s`, is `subfieldEvalHom`.

Example: for `g = X ^ 2 - a` and `p = X`, the matrix has columns `(0, 1)` and `(a, 0)`, and its characteristic
polynomial is `X ^ 2 - a`.

## Source

The degree control of multiplication matrices modulo a monic polynomial follows the anonymous Lean proof of resolution
of singularities posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December
2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.LargeField.Stab

section MulMatrix

variable {R : Type*} [CommRing R]

/-- The matrix of multiplication by `p` modulo `g` in the basis `1, X, …, X ^ (n - 1)`. -/
noncomputable def modMulMatrix (n : ℕ) (g p : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ((p * X ^ (j : ℕ)) %ₘ g).coeff i

/-- Base change of the multiplication matrix modulo a monic polynomial. -/
theorem modMulMatrix_map {S : Type*} [CommRing S] (f : R →+* S) {g : R[X]} (hg : g.Monic) (n : ℕ) (p : R[X]) :
    (modMulMatrix n g p).map f = modMulMatrix n (g.map f) (p.map f) := by
  ext i j
  simp only [modMulMatrix, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, map_modByMonic f hg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- The multiplication matrix modulo `g` is the left multiplication matrix in the power basis of `AdjoinRoot g`. -/
theorem leftMulMatrix_powerBasis'_mk {g : R[X]} (hg : g.Monic) (p : R[X]) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g p) = modMulMatrix g.natDegree g p := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X,
    ← map_pow, ← map_mul]
  show (AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g (p * X ^ (j : ℕ)))).coeff i = _
  rw [AdjoinRoot.modByMonicHom_mk]
  rfl

/-- **Cayley–Hamilton modulo `g`.** If `t` is a root of `g`, then `p(t)` is a root of the characteristic polynomial of
the multiplication matrix of `p` modulo `g`. -/
theorem eval₂_charpoly_modMulMatrix_eq_zero {S : Type*} [CommRing S] (f : R →+* S) {g : R[X]} (hg : g.Monic)
    {t : S} (ht : g.eval₂ f t = 0) (p : R[X]) :
    (modMulMatrix g.natDegree g p).charpoly.eval₂ f (p.eval₂ f t) = 0 := by
  have hCH : aeval (AdjoinRoot.mk g p) (modMulMatrix g.natDegree g p).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective (AdjoinRoot.powerBasis' hg).basis
    rw [map_zero, ← Polynomial.aeval_algHom_apply, leftMulMatrix_powerBasis'_mk]
    exact Matrix.aeval_self_charpoly _
  have h := congrArg (AdjoinRoot.lift f t ht) hCH
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, AdjoinRoot.lift_mk] at h
  have hf : (AdjoinRoot.lift f t ht).comp (algebraMap R (AdjoinRoot g)) = f :=
    RingHom.ext fun x => AdjoinRoot.lift_of ht
  rwa [hf] at h

variable [Nontrivial R] {σ : Type*}

/-- **Total degrees under division by a monic polynomial.** If the coefficients of `g` have total degree at most `c`
and those of `p` at most `d`, with `deg p ≤ N`, then the coefficients of `p mod g` have total degree at most
`d + (N + 1 - deg g) c`. -/
theorem totalDegree_coeff_modByMonic_le {g : (MvPolynomial σ R)[X]} (hg : g.Monic) {c : ℕ}
    (hgc : ∀ i, (g.coeff i).totalDegree ≤ c) (N : ℕ) {p : (MvPolynomial σ R)[X]} (hpN : p.natDegree ≤ N) {d : ℕ}
    (hpd : ∀ i, (p.coeff i).totalDegree ≤ d) (i : ℕ) :
    ((p %ₘ g).coeff i).totalDegree ≤ d + (N + 1 - g.natDegree) * c := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · rw [(Polynomial.Monic.natDegree_eq_zero hg).1 h0, modByMonic_one, coeff_zero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  induction N generalizing p d with
  | zero =>
    rw [(modByMonic_eq_self_iff hg).2 (degree_lt_degree (by omega))]
    exact (hpd i).trans (Nat.le_add_right _ _)
  | succ N ih =>
    by_cases hlt : N + 1 < g.natDegree
    · rw [(modByMonic_eq_self_iff hg).2 (degree_lt_degree (by omega))]
      exact (hpd i).trans (Nat.le_add_right _ _)
    rw [not_lt] at hlt
    set a := p.coeff (N + 1)
    set q := p - C a * (X ^ (N + 1 - g.natDegree) * g) with hq
    have hcoeff : ∀ k, q.coeff k = p.coeff k - a * (if N + 1 - g.natDegree ≤ k then
        g.coeff (k - (N + 1 - g.natDegree)) else 0) := fun k => by
      rw [hq, coeff_sub, coeff_C_mul, coeff_X_pow_mul']
    have hqN : q.natDegree ≤ N := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      simp only [hcoeff, show N + 1 - g.natDegree ≤ k by omega, ↓reduceIte]
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | hk'
      · rw [show N + 1 - (N + 1 - g.natDegree) = g.natDegree by omega, hg.coeff_natDegree, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hpN.trans_lt hk'),
          coeff_eq_zero_of_natDegree_lt (show g.natDegree < k - (N + 1 - g.natDegree) by omega), mul_zero,
          sub_zero]
    have hqd : ∀ k, (q.coeff k).totalDegree ≤ d + c := fun k => by
      rw [hcoeff]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((hpd k).trans (Nat.le_add_right _ _)) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hpd _) ?_)
      split_ifs
      · exact hgc _
      · rw [MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
    have hmod : q %ₘ g = p %ₘ g :=
      modByMonic_eq_of_dvd_sub hg ⟨-(C a * X ^ (N + 1 - g.natDegree)), by rw [hq]; ring⟩
    rw [← hmod]
    refine (ih hqN hqd).trans (le_of_eq ?_)
    rw [show N + 1 + 1 - g.natDegree = (N + 1 - g.natDegree) + 1 by omega, add_mul, one_mul]
    ring

/-- **Degrees of the multiplication matrix.** If the coefficients of `g` have total degree at most `c`, and `p` has
degree below `deg g` with coefficients of total degree at most `m`, then every entry of the multiplication matrix of
`p` modulo `g` has total degree at most `m + (deg g - 1) c`. -/
theorem totalDegree_modMulMatrix_le {g p : (MvPolynomial σ R)[X]} (hg : g.Monic) {c m : ℕ}
    (hgc : ∀ i, (g.coeff i).totalDegree ≤ c) (hp : p.natDegree < g.natDegree)
    (hpm : ∀ k, (p.coeff k).totalDegree ≤ m) (i j : Fin g.natDegree) :
    (modMulMatrix g.natDegree g p i j).totalDegree ≤ m + (g.natDegree - 1) * c := by
  have hj := j.isLt
  have hN : (p * X ^ (j : ℕ)).natDegree ≤ 2 * g.natDegree - 2 :=
    natDegree_mul_le.trans ((add_le_add (Nat.le_sub_one_of_lt hp) (natDegree_X_pow_le _)).trans (by omega))
  have hd : ∀ k, ((p * X ^ (j : ℕ)).coeff k).totalDegree ≤ m := fun k => by
    rw [coeff_mul_X_pow']
    split_ifs
    · exact hpm _
    · rw [MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  refine (totalDegree_coeff_modByMonic_le hg hgc _ hN hd i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  omega

end MulMatrix

section SubfieldEval

variable {Ω : Type*} [Field Ω] {K' Kc : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

/-- Evaluation at `s` of polynomials over `K'`, as a map into a subfield `Kc` containing `K'` and `s`. -/
noncomputable def subfieldEvalHom (hKc : K' ≤ Kc) (hsKc : ∀ i, s i ∈ Kc) : MvPolynomial (Fin e) K' →+* Kc :=
  MvPolynomial.eval₂Hom (Subfield.inclusion hKc) fun i => ⟨s i, hsKc i⟩

theorem coe_subfieldEvalHom (hKc : K' ≤ Kc) (hsKc : ∀ i, s i ∈ Kc) (Q : MvPolynomial (Fin e) K') :
    (subfieldEvalHom hKc hsKc Q : Ω) = MvPolynomial.aeval s Q := by
  have h : Kc.subtype.comp (subfieldEvalHom hKc hsKc) = (MvPolynomial.aeval s : MvPolynomial (Fin e) K' →ₐ[K'] Ω) :=
    MvPolynomial.ringHom_ext (fun a => by simp [subfieldEvalHom]; try rfl) fun i => by simp [subfieldEvalHom]
  exact RingHom.congr_fun h Q

end SubfieldEval

end Singularity.LargeField.Stab
