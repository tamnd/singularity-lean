/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.IntegralPow
import Singularity.Flows.Proof.Wound.PowVarSubst
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Splitting a series along the substitution `X_i ↦ X_i^p`

This file is part of item R-W of the plan for Statement F (issue #1434). Fix a variable `X_i` and
an integer `p > 0`, and write `s` for the substitution `X_i ↦ X_i^p` of
`Singularity.Polydisc.powVarSubst`. Every exponent is a stretched exponent plus `r` times the
exponent of `X_i`, with `0 ≤ r < p`, so every series `f` is `∑_{a < p} s^*(B_a) X_i^a`, where the
coefficient of `B_a` at `K` is that of `f` at the stretched `K` plus `a` at `i`.

Let `c` and `d` be families of series with integral coefficients and no constant terms, inverse
to each other under substitution. Then `B_a = c^*(d^* B_a)`, so the series `c(X_i^p)` split every
bounded series into `p` bounded pieces. The family `c(X_i^p)` is again integral without constant
terms, and every coefficient of a series is at most some coefficient of its image under it: this
is the last clause of `Singularity.Model.FibreExtendsToField`.

## Main results

* `Singularity.Polydisc.coeff_stretchExp_add_single_sum`: the coefficients of
  `∑_a s^*(G_a) X_i^a`.
* `Singularity.Polydisc.exists_sum_subst_powVarSubst_mul_X_pow`: the splitting of a bounded
  series along `c(X_i^p)`.
* `Singularity.Polydisc.hasIntegralCoeffs_subst_powVarSubst` and
  `Singularity.Polydisc.constantCoeff_subst_powVarSubst`: `c(X_i^p)` is integral without
  constant terms.
* `Singularity.Polydisc.exists_valuation_coeff_le_subst_powVarSubst`: the coefficient bound.

## Proof

In `∑_a s^*(G_a) X_i^a`, at the stretched `K` plus `a₀` at `i`, the term `a₀` contributes the
coefficient of `G_{a₀}` at `K`. For `a ≠ a₀` the remaining exponent has entry `p K_i + a₀ - a` at
`i`, which is prime to `p`, so the term vanishes. For the bound, `g = d^*(c^* g)`, and
`Singularity.Polydisc.exists_valuation_coeff_subst_le` bounds each coefficient of `g` by one of
`c^* g`, which is the coefficient of `s^*(c^* g)` at the stretched exponent.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

section Ring

variable {R σ : Type*} [CommRing R] [DecidableEq σ] {p : ℕ} {i : σ}

/-- Every exponent `L` is a stretched exponent plus `L_i mod p` at `i`. -/
theorem exists_stretchExp_add_single_mod (L : σ →₀ ℕ) :
    ∃ K, stretchExp p i K + Finsupp.single i (L i % p) = L := by
  have hle : Finsupp.single i (L i % p) ≤ L := Finsupp.single_le_iff.2 (Nat.mod_le _ _)
  have hdvd : p ∣ (L - Finsupp.single i (L i % p)) i := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact Nat.dvd_sub_mod (L i)
  obtain ⟨K, hK⟩ := exists_stretchExp_eq_iff.2 hdvd
  exact ⟨K, by rw [hK, tsub_add_cancel_of_le hle]⟩

/-- The coefficient of `∑_a G_a(X_i^p) X_i^a` at the stretched `K` plus `a₀` at `i` is the
coefficient of `G_{a₀}` at `K`. -/
theorem coeff_stretchExp_add_single_sum [Finite σ] (hp : p ≠ 0)
    (G : Fin p → MvPowerSeries σ R) (K : σ →₀ ℕ) (a₀ : Fin p) :
    coeff (stretchExp p i K + Finsupp.single i (a₀ : ℕ))
      (∑ a, subst (powVarSubst p i) (G a) * X i ^ (a : ℕ)) = coeff K (G a₀) := by
  rw [map_sum, Finset.sum_eq_single a₀]
  · rw [X_pow_eq, coeff_add_mul_monomial, mul_one, coeff_stretchExp_subst_powVarSubst hp]
  · intro a _ ha
    rw [X_pow_eq, coeff_mul_monomial]
    split_ifs with hle
    · have hai : a ≤ p * K i + a₀ := by
        simpa [stretchExp_self] using Finsupp.single_le_iff.1 hle
      have hnd : ¬ p ∣ (stretchExp p i K + Finsupp.single i (a₀ : ℕ) -
          Finsupp.single i (a : ℕ)) i := by
        intro hd
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, stretchExp_self,
          Finsupp.single_eq_same] at hd
        have hm := (Nat.modEq_iff_dvd' hai).2 hd
        rw [Nat.ModEq, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt,
          Nat.mod_eq_of_lt a₀.isLt] at hm
        exact ha (Fin.ext hm)
      rw [coeff_subst_powVarSubst_of_not_dvd hp _ hnd, zero_mul]
    · rfl
  · exact fun h => absurd (Finset.mem_univ a₀) h

/-- Substituting `c` and then `X_i ↦ X_i^p` is substituting `c(X_i^p)`. -/
theorem subst_powVarSubst_comp [Finite σ] (hp : p ≠ 0) {c : σ → MvPowerSeries σ R}
    (hc0 : ∀ m, constantCoeff (c m) = 0) (G : MvPowerSeries σ R) :
    subst (fun l => subst (powVarSubst (R := R) p i) (c l)) G =
      subst (powVarSubst p i) (subst c G) :=
  (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0)
    (hasSubst_powVarSubst (R := R) hp) G).symm

omit [DecidableEq σ] in
/-- If `c^* d = X`, then substituting `d` and then `c` is the identity. -/
theorem subst_subst_eq_self_of_subst_eq_X [Finite σ] {c d : σ → MvPowerSeries σ R}
    (hc0 : ∀ m, constantCoeff (c m) = 0) (hd0 : ∀ m, constantCoeff (d m) = 0)
    (hcd : ∀ m, subst c (d m) = X m) (G : MvPowerSeries σ R) : subst c (subst d G) = G := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hd0)
    (hasSubst_of_constantCoeff_zero hc0), show (fun m => subst c (d m)) = X from funext hcd,
    subst_self, id_eq]

/-- `g(X_i^p)` has no constant term when `g` has none. -/
theorem constantCoeff_subst_powVarSubst [Finite σ] (hp : p ≠ 0) {g : MvPowerSeries σ R}
    (hg : constantCoeff g = 0) : constantCoeff (subst (powVarSubst (R := R) p i) g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← stretchExp_zero (p := p) (i := i),
    coeff_stretchExp_subst_powVarSubst hp, coeff_zero_eq_constantCoeff_apply, hg]

end Ring

section Field

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0} [Finite σ] [DecidableEq σ] {p : ℕ}
  {i : σ}

/-- `g(X_i^p)` has integral coefficients when `g` does. -/
theorem hasIntegralCoeffs_subst_powVarSubst (hp : p ≠ 0) {g : MvPowerSeries σ P}
    (hg : HasIntegralCoeffs w g) : HasIntegralCoeffs w (subst (powVarSubst p i) g) := fun u => by
  by_cases hu : p ∣ u i
  · obtain ⟨J, rfl⟩ := exists_stretchExp_eq_iff.2 hu
    rw [coeff_stretchExp_subst_powVarSubst hp]
    exact hg J
  · rw [coeff_subst_powVarSubst_of_not_dvd hp g hu, map_zero]
    exact zero_le_one

/-- **Splitting along `c(X_i^p)`.** Let `c` and `d` be integral without constant terms with
`c^* d = X`. Every bounded series is `∑_{a < p} A_a(c(X_i^p)) X_i^a` with bounded `A_a`. -/
theorem exists_sum_subst_powVarSubst_mul_X_pow (hp : p ≠ 0) (i : σ)
    {c d : σ → MvPowerSeries σ P} (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hd0 : ∀ m, constantCoeff (d m) = 0) (hd : ∀ m, HasIntegralCoeffs w (d m))
    (hcd : ∀ m, subst c (d m) = X m) {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) :
    ∃ A : Fin p → MvPowerSeries σ P, (∀ a, IsUnitBounded w (A a)) ∧
      f = ∑ a, subst (fun l => subst (powVarSubst p i) (c l)) (A a) * X i ^ (a : ℕ) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨B, hBc⟩ : ∃ B : Fin p → MvPowerSeries σ P, ∀ a K,
      coeff K (B a) = coeff (stretchExp p i K + Finsupp.single i (a : ℕ)) f :=
    ⟨fun a K => coeff (stretchExp p i K + Finsupp.single i (a : ℕ)) f, fun _ _ => rfl⟩
  refine ⟨fun a => subst d (B a), fun a => isUnitBounded_of_le
    (LineFlows.coeff_subst_le w hd0 hd fun K => by rw [hBc]; exact hC _), ?_⟩
  simp_rw [subst_powVarSubst_comp hp hc0, subst_subst_eq_self_of_subst_eq_X hc0 hd0 hcd]
  ext L
  obtain ⟨K, hK⟩ := exists_stretchExp_add_single_mod (p := p) (i := i) L
  have key := coeff_stretchExp_add_single_sum (i := i) hp B K
    ⟨L i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩
  rw [hBc, Fin.val_mk, hK] at key
  exact key.symm

/-- **Coefficient bound.** Let `c` and `d` be integral without constant terms with `d^* c = X`.
Every coefficient of a series `g` is at most some coefficient of `g(c(X_i^p))`. -/
theorem exists_valuation_coeff_le_subst_powVarSubst (hp : p ≠ 0) (i : σ)
    {c d : σ → MvPowerSeries σ P} (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hd0 : ∀ m, constantCoeff (d m) = 0) (hd : ∀ m, HasIntegralCoeffs w (d m))
    (hdc : ∀ m, subst d (c m) = X m) (g : MvPowerSeries σ P) (e : σ →₀ ℕ) :
    ∃ e', w (coeff e g) ≤ w (coeff e' (subst (fun l => subst (powVarSubst p i) (c l)) g)) := by
  obtain ⟨J, hJ⟩ := exists_valuation_coeff_subst_le hd0 hd (subst c g) e
  rw [subst_subst_eq_self_of_subst_eq_X hd0 hc0 hdc] at hJ
  refine ⟨stretchExp p i J, ?_⟩
  rw [subst_powVarSubst_comp hp hc0, coeff_stretchExp_subst_powVarSubst hp]
  exact hJ

end Field

end Singularity.Polydisc
