/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationPowChar
import Singularity.Flows.HasseSchmidt
import Singularity.Flows.Proof.Level.Isometric.BoundedEval
import Singularity.Flows.Proof.Level.Isometric.TowerDivision
import Singularity.Flows.Proof.Level.OrderPNilpotent
import Singularity.Flows.Proof.Level.Terminal

/-!
# Substitutions and automorphisms of the closed unit polydisc for the kernel layers

This file is part of item F36 of the plan for the proof of Statement F (issue #1434), the generic form of the kernel layers of item A3 (rule R1a of the W10 paper, §7 of the A0 spike).
It holds the facts on the closed unit polydisc and on derivations that the kernel layers of an iterative Hasse-Schmidt map use (`Singularity/Flows/Proof/Wound/HasseKernel.lean`).

For `p ≠ 0` let `powSubst P p a` be the substitution `X_a ↦ X_a^p` that keeps the other variables.
In characteristic `p` the partial derivative `∂_a` kills every series `H(X_a^p)`, and conversely every series `G` with `∂_a G = 0` is `H(X_a^p)` for the residue part `H` of `G` of residue `0`.
A family `(X_0, Φ_1, ..., Φ_r)` with integral coefficients and constant terms `0`, whose linear part sends `X_l` to `X_l` plus a multiple of `X_0`, is an automorphism of the closed unit polydisc.
Let `E` be a derivation with `E^p = 0` and `E y = 1` over a field of characteristic `p`. Then `E` kills `Σ_(i<p) (-y)^i E^i f / i!`.

## Main results

* `Singularity.Polydisc.eq_subst_powSubst_of_pderiv_eq_zero`: a series with `∂_a G = 0` is `H(X_a^p)`.
* `Singularity.Polydisc.isUnitPolydiscAutomorphism_cons_X_zero`: the family `(X_0, Φ)` is an automorphism of the closed unit polydisc.
* `Singularity.derivation_apply_sum_neg_pow_mul_eq_zero`: `E` kills the projection `Σ_(i<p) (-y)^i E^i f / i!`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

section Taylor

variable {R S : Type*} [Field R] [CommRing S] [Algebra R S] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Let `E^p = 0` and `E y = 1`. Then `E` kills `Σ_(i<p) (-y)^i E^i f / i!`. -/
theorem derivation_apply_sum_neg_pow_mul_eq_zero (E : Derivation R S S) (hE : E.toLinearMap ^ p = 0)
    {y : S} (hy : E y = 1) (f : S) :
    E (∑ i ∈ Finset.range p, ((i.factorial : R)⁻¹) • ((-y) ^ i * (E.toLinearMap ^ i) f)) = 0 := by
  have hp : p.Prime := Fact.out
  set a : ℕ → S := fun i => (i.factorial : R)⁻¹ • ((-y) ^ i * (E.toLinearMap ^ (i + 1)) f) with ha
  have hpow (i : ℕ) : (E.toLinearMap ^ (i + 1)) f = E ((E.toLinearMap ^ i) f) := by
    rw [pow_succ', Module.End.mul_apply]
    rfl
  have hstep (i : ℕ) (hi : i + 1 < p) :
      E (((i + 1).factorial : R)⁻¹ • ((-y) ^ (i + 1) * (E.toLinearMap ^ (i + 1)) f)) =
        a (i + 1) - a i := by
    have hne : ((i + 1 : ℕ) : R) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff R p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi
    have hfac : algebraMap R S ((i + 1).factorial : R)⁻¹ * ((i + 1 : ℕ) : S) =
        algebraMap R S (i.factorial : R)⁻¹ := by
      rw [← map_natCast (algebraMap R S), ← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        mul_comm _ ((i + 1 : ℕ) : R), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [Algebra.smul_def, E.leibniz, E.map_algebraMap, smul_zero, add_zero, E.leibniz,
      E.leibniz_pow, map_neg, hy, ← hpow, Nat.add_sub_cancel, ha]
    simp only [smul_eq_mul, nsmul_eq_mul]
    simp only [Algebra.smul_def]
    linear_combination (-((-y) ^ i * (E.toLinearMap ^ (i + 1)) f)) * hfac
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  rw [map_sum, Finset.sum_range_succ', Finset.sum_congr rfl fun i hi =>
    hstep i (by simpa using Finset.mem_range.1 hi), Finset.sum_range_sub]
  simp [ha, hE]

end Taylor

end Singularity
