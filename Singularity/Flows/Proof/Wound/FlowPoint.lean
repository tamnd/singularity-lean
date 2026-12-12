/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Polydisc.SubringNewton
import Singularity.Flows.Proof.Wound.LineFlow

/-!
# Line flows at points and cleared truncations

This file is PR 3 of row 3 of the plan for (O') in the proof of Statement F (issue #1434), used for the removal of the poles in the descent on levels (Handbook Section 19.3, subsection "The descent on levels"). Let `P` be a spherically complete field with a valuation `w`, written multiplicatively as an absolute value.

* `Singularity.LineFlows.IsLineFlow.valueAt_point`: a line flow `φ` for the coordinates `β` in the direction `i` with speed `λ`, evaluated at a point `x` of the open unit polydisc and a time `s` with `|s| < 1`, gives a point `φ(s, x)` of the open unit polydisc with `β_m(φ(s, x)) = β_m(x) + λ s` for `m = i` and `β_m(φ(s, x)) = β_m(x)` otherwise.
* `Singularity.Overconvergence.clearedTrunc`: the truncation of a series `f` in each variable at `N`, with the variables replaced by polynomials `g_i` and the denominators cleared by a polynomial `H`.
* `Singularity.Overconvergence.eval₂_clearedTrunc`: at a point `x` where `H` does not vanish, the cleared truncation takes the value `H(x)^(|σ| N)` times the truncation of `f` at the point `g(x) / H(x)`.
* `Singularity.Overconvergence.valuation_valueAt_sub_sum_Iic_le`: at a point of the polydisc of radius `ρ < 1`, the value of a series with coefficients of absolute value at most `B` differs from its truncation in each variable at `N` by at most `B ρ^(N + 1)`.

The value of `β_m(φ)` at `(s, x)` is computed twice: through the substitution rule `HasValueAt.subst` it is the value of `β_m` at `φ(s, x)`, and through the identity `β_m(φ) = β_m + λ X_none` of a line flow it is `β_m(x) + λ s`.
-/

open Polynomial MvPowerSeries NNReal
open Singularity.Polydisc

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0}

namespace Singularity.LineFlows

variable {σ : Type*}

/-- **The flow from a point.** The flow from a point `x` of the open polydisc for a time `s`
with `|s| < 1` is a point of the open polydisc that moves `β_i` by `λ s` and keeps the other
coordinates. -/
theorem IsLineFlow.valueAt_point [DecidableEq σ] [Fintype σ] (hsc : IsSphericallyComplete w)
    {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P}
    (h : IsLineFlow w β i lam φ) {B : ℝ≥0} (hB : ∀ m u, w (coeff u (β m)) ≤ B) {x : σ → P}
    (hx : InOpenUnitPolydisc w x) {s : P} (hs : w s < 1) :
    InOpenUnitPolydisc w (fun l => valueAt w (fun o : Option σ => o.elim s x) (φ l)) ∧
      ∀ m, valueAt w (fun l => valueAt w (fun o : Option σ => o.elim s x) (φ l)) (β m) =
        valueAt w x (β m) + if m = i then lam * s else 0 := by
  set y : Option σ → P := fun o => o.elim s x
  have hy : InOpenUnitPolydisc w y := fun o => by
    cases o with
    | none => exact hs
    | some l => exact hx l
  have hb : InOpenUnitPolydisc w fun l => valueAt w y (φ l) :=
    inOpenUnitPolydisc_valueAt hsc h.coeff_le (fun m => by rw [h.constantCoeff_eq, map_zero]; exact zero_lt_one) hy
  refine ⟨hb, fun m => ?_⟩
  have h1 : HasValueAt w y (subst φ (β m)) (valueAt w (fun l => valueAt w y (φ l)) (β m)) :=
    HasValueAt.subst hsc h.coeff_le h.constantCoeff_eq (isUnitBounded_of_le (hB m)) hy
      (fun l => hasValueAt_valueAt hsc (h.coeff_le l) hy) (hasValueAt_valueAt hsc (hB m) hb)
  have h2 : HasValueAt w y (subst (spaceVars (P := P)) (β m)) (valueAt w x (β m)) := by
    refine HasValueAt.subst hsc (fun l u => ?_) (fun l => constantCoeff_spaceVars l)
      (isUnitBounded_of_le (hB m)) hy (fun l => hasValueAt_X y (some l))
      (hasValueAt_valueAt hsc (hB m) hx)
    rw [spaceVars, MvPowerSeries.coeff_X]
    split_ifs <;> simp
  have h3 : HasValueAt w y (subst (spaceVars (P := P)) (β m) + if m = i then MvPowerSeries.C lam * MvPowerSeries.X none else 0)
      (valueAt w x (β m) + if m = i then lam * s else 0) := by
    split_ifs
    · exact h2.add ((hasValueAt_X y none).C_mul lam)
    · simpa only [add_zero] using h2
  rw [← h.subst_eq m] at h3
  exact h1.valueAt_eq.symm.trans h3.valueAt_eq

end Singularity.LineFlows

namespace Singularity.Overconvergence

/-- **Cleared truncation.** The truncation of `f` in each variable at `N`, with the variables
replaced by the polynomials `g_i` and the denominators cleared by `H`. -/
noncomputable def clearedTrunc {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPowerSeries σ P)
    (N : ℕ) (g : σ → P[X]) (H : P[X]) : P[X] :=
  ∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
    Polynomial.C (coeff u f) * (u.prod fun i e => g i ^ e) * H ^ (Fintype.card σ * N - u.degree)

/-- An exponent at most `N` in each variable has degree at most `|σ| N`. -/
theorem degree_le_of_mem_Iic {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} {u : σ →₀ ℕ}
    (hu : u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)) :
    u.degree ≤ Fintype.card σ * N := by
  rw [Finset.mem_Iic] at hu
  rw [Finsupp.degree_eq_sum, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => hu i

/-- **The value of a cleared truncation.** At a point `x` where `H` does not vanish, the cleared
truncation is `H(x)^(|σ| N)` times the truncation of `f` at `g(x) / H(x)`. -/
theorem eval₂_clearedTrunc {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPowerSeries σ P)
    (N : ℕ) (g : σ → P[X]) (H : P[X]) (σ' : P →+* Q) (x : Q) (hx : H.eval₂ σ' x ≠ 0) :
    (clearedTrunc f N g H).eval₂ σ' x = H.eval₂ σ' x ^ (Fintype.card σ * N) *
      ∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
        σ' (coeff u f) * pointMonomial (fun i => (g i).eval₂ σ' x / H.eval₂ σ' x) u := by
  rw [clearedTrunc, eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [eval₂_mul, eval₂_mul, Polynomial.eval₂_C, eval₂_pow, Finsupp.prod, eval₂_finsetProd, pointMonomial,
    Finsupp.prod, pow_sub₀ _ hx (degree_le_of_mem_Iic hu), Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [eval₂_pow, div_pow, Finset.prod_div_distrib]
  field_simp

/-- **Truncation in each variable.** At a point of the polydisc of radius `ρ < 1`, the value of a
series with coefficients of absolute value at most `B` differs from its truncation in each
variable at `N` by at most `B ρ^(N + 1)`. -/
theorem valuation_valueAt_sub_sum_Iic_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries σ P} {B : ℝ≥0} (hf : ∀ u, w (coeff u f) ≤ B) {ρ : ℝ≥0} (hρ : ρ < 1)
    {z : σ → P} (hz : ∀ i, w (z i) ≤ ρ) (N : ℕ) :
    w (valueAt w z f - ∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
      coeff u f * pointMonomial z u) ≤ B * ρ ^ (N + 1) := by
  have hv := hasValueAt_valueAt hsc hf fun i => (hz i).trans_lt hρ
  refine (hasValueAt_iff_hasValuedSum.1 hv).valuation_sub_sum_le _ fun u hu => ?_
  rw [Finset.mem_Iic, Finsupp.le_def] at hu
  push Not at hu
  obtain ⟨i, hi⟩ := hu
  have hdeg : N + 1 ≤ u.degree := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.single_le_sum (f := fun j => u j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans' (by simpa using hi)
  rw [map_mul]
  exact mul_le_mul' (hf u) ((valuation_pointMonomial_le hz u).trans
    (pow_le_pow_of_le_one zero_le hρ.le hdeg))

end Singularity.Overconvergence
