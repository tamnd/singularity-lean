/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.ArtinSchreierDivision

/-!
# One layer of the kernel coordinates of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow.
One layer passes from coordinates `c_0, ..., c_r` of the kernel `B_k` of the flow to coordinates `c_0^p, F_1, ..., F_r` of `B_(k+1)`.
This part gives the facts about series on the closed unit polydisc that the step uses.

For `p ≠ 0` let `powSubst P p a` be the substitution `X_a ↦ X_a^p` that keeps the other variables.
In characteristic `p` the partial derivative `∂_a` kills every series `H(X_a^p)`, and conversely every series `G` with `∂_a G = 0` is `H(X_a^p)` for the residue part `H` of `G` of residue `0`.
The coefficients of `H(X_a^p)` are those of `H`, placed at the exponents with `p ∣ d_a`, so the substitution keeps the sup norm of a bounded series on the closed unit polydisc.
Substituting `c` after `X_0 ↦ X_0^p` is substituting `(c_0^p, c_1, ..., c_r)`.

A family `(X_0, Φ_1, ..., Φ_r)` with integral coefficients and constant terms `0`, whose linear part sends `X_l` to `X_l` plus a multiple of `X_0`, is an automorphism of the closed unit polydisc: the matrix of its linear part is lower triangular with `1` on the diagonal.

## Main results

* `Singularity.Polydisc.pderiv_subst_powSubst`: `∂_a H(X_a^p) = 0` in characteristic `p`.
* `Singularity.Polydisc.eq_subst_powSubst_of_pderiv_eq_zero`: a series with `∂_a G = 0` is `H(X_a^p)` with `H` its residue part of residue `0`.
* `Singularity.Polydisc.unitNorm_subst_powSubst`: `H(X_a^p)` is bounded with the sup norm of `H`.
* `Singularity.Polydisc.subst_subst_powSubst_zero`: `(H(X_0^p))(c) = H(c_0^p, c_1, ..., c_r)`.
* `Singularity.Polydisc.isUnitPolydiscAutomorphism_cons_X_zero`: the family `(X_0, Φ)` is an automorphism of the closed unit polydisc.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

section PowSubst

/-- In characteristic `p`, the partial derivative `∂_a` kills every series `H(X_a^p)`. -/
theorem pderiv_subst_powSubst [CharP P p] (hp : p ≠ 0) (a : Fin j) (H : MvPowerSeries (Fin j) P) :
    pderiv a (subst (powSubst P p a) H) = 0 := by
  ext d
  rw [coeff_pderiv, coeff_subst_powSubst hp, map_zero]
  split_ifs with h
  · have h' := (CharP.cast_eq_zero_iff P p _).2 h
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at h'
    rw [h', mul_zero]
  · rw [zero_mul]

/-- In characteristic `p`, a series `G` with `∂_a G = 0` is `H(X_a^p)` for its residue part `H`
of residue `0`. -/
theorem eq_subst_powSubst_of_pderiv_eq_zero [CharP P p] (hp : p ≠ 0) (a : Fin j)
    {G : MvPowerSeries (Fin j) P} (hG : pderiv a G = 0) :
    G = subst (powSubst P p a) (residuePart p a 0 G) := by
  ext d
  rw [coeff_subst_powSubst hp, coeff_residuePart]
  split_ifs with h
  · have hd : Finsupp.update (Finsupp.update d a (d a / p)) a
        (p * Finsupp.update d a (d a / p) a + 0) = d := by
      ext t
      by_cases ht : t = a
      · subst ht
        simp [Nat.mul_div_cancel' h]
      · simp [Finsupp.update_apply, ht]
    rw [hd]
  · have hd : d a ≠ 0 := fun h0 => h (h0 ▸ dvd_zero p)
    have hle : Finsupp.single a 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hd)
    have h1 := congrArg (coeff (d - Finsupp.single a 1)) hG
    rw [coeff_pderiv, map_zero, tsub_add_cancel_of_le hle] at h1
    have h2 : (((d - Finsupp.single a 1 : Fin j →₀ ℕ) a : ℕ) : P) + 1 ≠ 0 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd)]
      rwa [Ne, CharP.cast_eq_zero_iff P p]
    exact (mul_eq_zero.1 h1).resolve_right h2

/-- The series `H(X_a^p)` is bounded on the closed unit polydisc, with the sup norm of `H`. -/
theorem unitNorm_subst_powSubst (hp : p ≠ 0) (a : Fin j) {H : MvPowerSeries (Fin j) P}
    (hH : IsUnitBounded w H) :
    IsUnitBounded w (subst (powSubst P p a) H) ∧
      unitNorm w (subst (powSubst P p a) H) = unitNorm w H := by
  have hle : ∀ d, (w (coeff d (subst (powSubst P p a) H)) : ℝ) ≤ unitNorm w H := fun d => by
    rw [coeff_subst_powSubst hp]
    split_ifs
    · exact hH.coeff_le _
    · rw [map_zero, NNReal.coe_zero]
      exact unitNorm_nonneg _
  have hb : IsUnitBounded w (subst (powSubst P p a) H) := isUnitBounded_of_forall hle
  refine ⟨hb, le_antisymm (unitNorm_le_of_forall (unitNorm_nonneg _) hle)
    (unitNorm_le_of_forall (unitNorm_nonneg _) fun t => ?_)⟩
  have ht : Finsupp.update (Finsupp.update t a (p * t a)) a
      (Finsupp.update t a (p * t a) a / p) = t := by
    ext s
    by_cases hs : s = a
    · subst hs
      simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
    · simp [Finsupp.update_apply, hs]
  have h := hb.coeff_le (Finsupp.update t a (p * t a))
  rwa [coeff_subst_powSubst hp, ite_eq_left (by simp), ht] at h

/-- Substituting `c` after `X_0 ↦ X_0^p` is substituting `(c_0^p, c_1, ..., c_r)`. -/
theorem subst_subst_powSubst_zero {τ : Type*} {r : ℕ} {c : Fin (r + 1) → MvPowerSeries τ P}
    (hc : ∀ l, constantCoeff (c l) = 0) (hp : p ≠ 0) (H : MvPowerSeries (Fin (r + 1)) P) :
    subst c (subst (powSubst P p 0) H) = subst (Fin.cons (c 0 ^ p) fun l => c l.succ) H := by
  have hs : HasSubst (powSubst P p (0 : Fin (r + 1))) :=
    hasSubst_of_constantCoeff_zero fun m => by
      simp only [powSubst, map_pow, constantCoeff_X]
      exact zero_pow (by split_ifs <;> simp [hp])
  have hc' := hasSubst_of_constantCoeff_zero hc
  rw [subst_comp_subst_apply hs hc']
  congr 1
  funext m
  refine Fin.cases ?_ (fun l => ?_) m
  · simp only [powSubst, ite_true, subst_pow hc', subst_X hc', Fin.cons_zero]
  · simp only [powSubst, ite_eq_right (Fin.succ_ne_zero l), pow_one, subst_X hc', Fin.cons_succ]

end PowSubst

section Automorphism

/-- The family `(X_0, Φ_1, ..., Φ_r)` is an automorphism of the closed unit polydisc when the `Φ_l`
have integral coefficients and constant terms `0` and the linear part of `Φ_l` is `X_l` plus a
multiple of `X_0`: the matrix of the linear part is lower triangular with `1` on the diagonal. -/
theorem isUnitPolydiscAutomorphism_cons_X_zero {r : ℕ}
    {Φ : Fin r → MvPowerSeries (Fin (r + 1)) P} (hΦ : ∀ l u, w (coeff u (Φ l)) ≤ 1)
    (hΦ0 : ∀ l, constantCoeff (Φ l) = 0)
    (hlin : ∀ l (b : Fin (r + 1)), b ≠ 0 →
      coeff (Finsupp.single b 1) (Φ l) = if b = l.succ then 1 else 0) :
    IsUnitPolydiscAutomorphism w
      (Fin.cons (X 0) Φ : Fin (r + 1) → MvPowerSeries (Fin (r + 1)) P) := by
  have hX : ∀ b : Fin (r + 1), coeff (Finsupp.single b 1) (X 0 : MvPowerSeries (Fin (r + 1)) P) =
      if b = 0 then 1 else 0 := fun b => by
    rw [coeff_X]
    by_cases hb : b = 0
    · rw [ite_eq_left (by rw [hb]), ite_eq_left hb]
    · rw [ite_eq_right fun h => hb (Finsupp.single_left_injective one_ne_zero h), ite_eq_right hb]
  refine ⟨fun a u => ?_, fun a => ?_, ?_⟩
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
    · rw [Fin.cons_zero, coeff_X]
      split_ifs <;> simp
    · rw [Fin.cons_succ]
      exact hΦ l u
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
    · simp
    · simp [hΦ0 l]
  · rw [Matrix.det_of_isLowerTriangular _ fun a b hab => ?_]
    · rw [Finset.prod_eq_one fun a _ => ?_, map_one]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
      · simp [hX]
      · simp [hlin l l.succ (Fin.succ_ne_zero l)]
    · rw [OrderDual.toDual_lt_toDual] at hab
      have hb : b ≠ 0 := fun h => by
        rw [h] at hab
        exact Fin.not_lt_zero a hab
      simp only [Matrix.of_apply]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
      · rw [Fin.cons_zero, hX, ite_eq_right hb]
      · rw [Fin.cons_succ, hlin l b hb, ite_eq_right]
        rintro rfl
        exact lt_irrefl _ hab

end Automorphism

end Polydisc

end Singularity
