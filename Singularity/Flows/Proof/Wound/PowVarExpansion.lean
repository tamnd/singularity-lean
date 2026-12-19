/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OrthonormalReduce
import Singularity.Flows.Proof.Polydisc.IntegralPow
import Singularity.Flows.Proof.Wound.PowVarSubst

/-!
# Expansion in a shifted variable and `p`-th roots under an isometric embedding

This file is part of item R-W of the plan for Statement F (issue #1434). Let `P` be a field with
an absolute value `w`, fix a variable `X_i` and a nonzero `r ∈ P`. For a series `V` put
`g = r X_i + V`. Then `X_i = r⁻¹ (g - V)`, and the binomial theorem writes each power `X_i^a`
with `a < p` as a combination of the powers `g^j`, `j < p`, with coefficients `V^(a-j)` times
constants. So a series written with coefficients `c^*(A_a)` in the powers of `X_i` is also
written with coefficients `c^*(A'_j)` in the powers of `g` when `V = c^*(W)`, and the new
coefficients are bounded when the old ones and `W` are.

Second, let `ι : P → Q` be an isometric embedding into a field of characteristic `p`, and let `c`
and `d` be substitutions with constant terms `0`, `d` integral, with `d^* c^* = id`. If
`c^*(F) = r^p X_i + G^p` and `W^p = τ₀^*(ι F)` for an integral substitution `τ₀`, then there is
an integral substitution `t` that sends `ι` of `X_i ↦ X_i^p` applied to `c_l` to `τ₀ l`, and
sends `ι (r X_i + G(X_i^p))` to `W`.

## Main results

* `Singularity.Polydisc.X_pow_eq_sum_smul_X_add_pow`: `X_i^a` in powers of `r X_i + V`.
* `Singularity.Polydisc.exists_sum_subst_mul_smul_X_add_pow`: the expansion of a series in
  powers of `r X_i + c^*(W)`, with bounded coefficients.
* `Singularity.Polydisc.exists_subst_eq_of_pow_eq_subst_map`: the integral substitution `t`.

## Proof

For the second statement put `e_m = τ₀^*(ι d_m)`, an integral substitution with constant terms
`0` such that `τ₀^*(ι d^* f) = e^*(ι f)`. Then `e^*(ι c_l) = τ₀ l` and
`W^p = ι(r)^p e_i + V^p` for `V = e^*(ι G)`. In characteristic `p` the series
`T = ι(r)⁻¹ (W - V)` has `T^p = e_i`, so it is integral with constant term `0`
(`Singularity.Polydisc.HasIntegralCoeffs.of_pow`). Replacing `e_i` by `T` gives `t`; then
`t` after `X_i ↦ X_i^p` is `e`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

section Expansion

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ}

/-- For `a < p` and `r ≠ 0`, the power `X_i^a` is a combination of the powers `(r X_i + V)^j`,
`j < p`, with coefficients `r^(-a) C(a, j) (-1)^(a-j) V^(a-j)`. -/
theorem X_pow_eq_sum_smul_X_add_pow (i : σ) {r : P} (hr : r ≠ 0) (V : MvPowerSeries σ P)
    (a : Fin p) :
    (X i : MvPowerSeries σ P) ^ (a : ℕ) = ∑ j : Fin p,
      C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P) * (-1) ^ ((a : ℕ) - j)) * V ^ ((a : ℕ) - j) *
        (r • X i + V) ^ (j : ℕ) := by
  generalize hg : r • X i + V = g
  have hX : (X i : MvPowerSeries σ P) = C r⁻¹ * (g + -V) := by
    rw [← hg, add_neg_cancel_right, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr,
      map_one, one_mul]
  have hs : Finset.range ((a : ℕ) + 1) ⊆ Finset.range p :=
    Finset.range_subset_range.2 (Nat.succ_le_of_lt a.isLt)
  rw [hX, mul_pow, add_pow, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
      C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P) * (-1) ^ ((a : ℕ) - j)) * V ^ ((a : ℕ) - j) *
        g ^ j) p, ← Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [neg_pow V]
    simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
    ring
  · intro m _ hm
    have hlt : (a : ℕ) < m := by simpa using hm
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- A series written with bounded coefficients `c^*(A_a)` in the powers `X_i^a`, `a < p`, is
also written with bounded coefficients `c^*(A'_j)` in the powers `(r X_i + c^*(W))^j`, for
`r ≠ 0` and `W` bounded. -/
theorem exists_sum_subst_mul_smul_X_add_pow (i : σ) {c : σ → MvPowerSeries σ P} (hc : HasSubst c)
    {r : P} (hr : r ≠ 0) {W : MvPowerSeries σ P} (hW : IsUnitBounded w W)
    {A : Fin p → MvPowerSeries σ P} (hA : ∀ a, IsUnitBounded w (A a)) {f : MvPowerSeries σ P}
    (hf : f = ∑ a, subst c (A a) * X i ^ (a : ℕ)) :
    ∃ A' : Fin p → MvPowerSeries σ P, (∀ j, IsUnitBounded w (A' j)) ∧
      f = ∑ j, subst c (A' j) * (r • X i + subst c W) ^ (j : ℕ) := by
  have hWk : ∀ k : ℕ, IsUnitBounded w (W ^ k) := fun k => by
    induction k with
    | zero => simpa using isUnitBounded_C (σ := σ) (w := w) 1
    | succ k ih => rw [pow_succ]; exact ih.mul hW
  refine ⟨fun j => ∑ a : Fin p, C (r⁻¹ ^ (a : ℕ) * ((a : ℕ).choose j : P) *
    (-1) ^ ((a : ℕ) - j)) * A a * W ^ ((a : ℕ) - j), fun j => ?_, ?_⟩
  · exact isUnitBounded_finsetSum _ fun a => ((isUnitBounded_C _).mul (hA a)).mul (hWk _)
  · rw [hf]
    simp_rw [X_pow_eq_sum_smul_X_add_pow i hr (subst c W), Finset.mul_sum]
    rw [← coe_substAlgHom hc]
    simp_rw [map_sum, map_mul, map_pow, Finset.sum_mul]
    rw [coe_substAlgHom]
    simp_rw [subst_C]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

end Expansion

section Root

variable {P Q σ τ : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}
  [Finite σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] [CharP Q p]

/-- Let `ι` be an isometric embedding into a field of characteristic `p`, and `c`, `d`
substitutions with constant terms `0`, `d` integral, with `d^* c^* = id` and
`c^*(F) = r^p X_i + G^p`, `r ≠ 0`. If `W^p = τ₀^*(ι F)` for an integral substitution `τ₀` with
constant terms `0`, then an integral substitution `t` with constant terms `0` sends `ι` of
`c_l(X_i^p)` to `τ₀ l` and `ι (r X_i + G(X_i^p))` to `W`. -/
theorem exists_subst_eq_of_pow_eq_subst_map (ι : P →+* Q) (hι : ∀ x, w' (ι x) = w x) (i : σ)
    {c d : σ → MvPowerSeries σ P} (hd0 : ∀ m, constantCoeff (d m) = 0)
    (hd : ∀ m, HasIntegralCoeffs w (d m)) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hdc : ∀ m, subst d (c m) = X m) {F G : MvPowerSeries σ P} {r : P} (hr : r ≠ 0)
    (hF : subst c F = r ^ p • X i + G ^ p) {τ₀ : σ → MvPowerSeries τ Q}
    (hτ0 : ∀ m, constantCoeff (τ₀ m) = 0) (hτ : ∀ m, HasIntegralCoeffs w' (τ₀ m))
    {W : MvPowerSeries τ Q} (hW : W ^ p = subst τ₀ (map ι F)) :
    ∃ t : σ → MvPowerSeries τ Q, (∀ m, constantCoeff (t m) = 0) ∧
      (∀ m, HasIntegralCoeffs w' (t m)) ∧
      (∀ l, subst t (map ι (subst (powVarSubst p i) (c l))) = τ₀ l) ∧
      subst t (map ι (r • X i + subst (powVarSubst p i) G)) = W := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP (MvPowerSeries τ Q) p :=
    charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries τ Q)).injective p
  have hds := hasSubst_of_constantCoeff_zero hd0
  have hτs := hasSubst_of_constantCoeff_zero hτ0
  set e : σ → MvPowerSeries τ Q := fun m => subst τ₀ (map ι (d m)) with he
  have he0 : ∀ m, constantCoeff (e m) = 0 := fun m =>
    constantCoeff_subst_eq_zero hτs hτ0 (by rw [constantCoeff_map, hd0, map_zero])
  have he1 : ∀ m, HasIntegralCoeffs w' (e m) := fun m u => by
    obtain ⟨v, hv⟩ := exists_valuation_coeff_subst_le hτ0 hτ (map ι (d m)) u
    exact hv.trans ((hd m).map_of_isometry ι hι v)
  have hes := hasSubst_of_constantCoeff_zero he0
  have hde : ∀ f, subst τ₀ (map ι (subst d f)) = subst e (map ι f) := fun f => by
    rw [map_subst hds, subst_comp_subst_apply (hds.map ι) hτs]
  have hce : ∀ l, subst e (map ι (c l)) = τ₀ l := fun l => by
    rw [← hde, hdc, map_X, subst_X hτs]
  have hdF : subst d (subst c F) = F := by
    have hX : (fun m => subst d (c m)) = X := funext hdc
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0) hds, hX, subst_self, id_eq]
  have hWV : W ^ p - subst e (map ι G) ^ p = C (ι r) ^ p * e i := by
    rw [hW, ← hdF, hde, hF, smul_eq_C_mul]
    simp only [map_add, map_mul, map_pow, map_C, map_X, subst_add hes, subst_mul hes,
      subst_pow hes, subst_C, subst_X hes]
    exact add_sub_cancel_right _ _
  have hr' : ι r ≠ 0 := (map_ne_zero ι).2 hr
  set T := C (ι r)⁻¹ * (W - subst e (map ι G)) with hT
  have hTp : T ^ p = e i := by
    rw [hT, mul_pow, sub_pow_char, hWV, ← mul_assoc, ← mul_pow, ← map_mul, inv_mul_cancel₀ hr',
      map_one, one_pow, one_mul]
  set t := Function.update e i T with ht
  have ht0 : ∀ m, constantCoeff (t m) = 0 ∧ HasIntegralCoeffs w' (t m) := fun m => by
    by_cases hm : m = i
    · have h0 : constantCoeff (T ^ p) = 0 := by rw [hTp]; exact he0 i
      have h1 : HasIntegralCoeffs w' (T ^ p) := by rw [hTp]; exact he1 i
      rw [hm, ht, Function.update_self]
      exact ⟨constantCoeff_eq_zero_of_pow h0, h1.of_pow⟩
    · rw [ht, Function.update_of_ne hm]
      exact ⟨he0 m, he1 m⟩
  have hts := hasSubst_of_constantCoeff_zero fun m => (ht0 m).1
  have hpow : ∀ m, subst t (map ι (powVarSubst p i m)) = e m := fun m => by
    by_cases hm : m = i
    · rw [hm, powVarSubst_self, map_pow, map_X, subst_pow hts, subst_X hts, ht,
        Function.update_self, hTp]
    · rw [powVarSubst_of_ne hm, map_X, subst_X hts, ht, Function.update_of_ne hm]
  have hv := hasSubst_powVarSubst (R := P) (i := i) hp0
  have hte : ∀ f, subst t (map ι (subst (powVarSubst p i) f)) = subst e (map ι f) := fun f => by
    rw [map_subst hv, subst_comp_subst_apply (hv.map ι) hts]
    congr 1
    funext m
    exact hpow m
  refine ⟨t, fun m => (ht0 m).1, fun m => (ht0 m).2, fun l => by rw [hte, hce], ?_⟩
  rw [smul_eq_C_mul, map_add, map_mul, map_C, map_X, subst_add hts, subst_mul hts, subst_C,
    subst_X hts, hte, ht, Function.update_self, hT, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hr', map_one, one_mul, sub_add_cancel]

end Root

end Singularity.Polydisc
