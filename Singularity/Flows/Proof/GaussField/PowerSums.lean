/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Expand
import Singularity.Flows.Proof.PBasis.NormForm

/-!
# Sums of monomials times `p`-th powers of power series

Let `N` be an ultrametric normed field of characteristic `p` and `u_1, …, u_k` an orthonormal
`p`-basis of `N`. Every power series `F` in finitely many variables `T` over `N` can be written as

`F = ∑_I ∑_J u^I T^J f_{I,J}^p`,

where `I` and `J` run over the digit vectors with entries below `p`. If `F` is bounded, the
`f_{I,J}` are bounded and `|f_{I,J}|^p ≤ |F|` for the sup norm. This is the step that later shows
that `u` together with the variables is an orthonormal `p`-basis of the completed field of bounded
series, in the power-series layer of Statement F (issue #1434).

## Main definitions

* `Singularity.GaussField.digitExponent J`: the exponent with entries `J m`, for `J : σ → Fin p`.
* `Singularity.GaussField.lowDigits e` and `Singularity.GaussField.highPart p e`: the entrywise
  remainder and quotient of an exponent `e` by `p`.
* `Singularity.GaussField.pPowerSum u f`: the series `∑_I ∑_J u^I T^J f_{I,J}^p`.

## Main results

* `Singularity.GaussField.coeff_pPowerSum`: the coefficient of `pPowerSum u f` at `J + p e` is
  `∑_I u^I (coeff e f_{I,J})^p`.
* `Singularity.GaussField.isBoundedSeries_and_supNorm_pow_le`: the bound `|f_{I,J}|^p ≤ |F|`.
* `Singularity.GaussField.exists_eq_pPowerSum`: every bounded series is such a sum.

## Proof

In characteristic `p`, `g^p` is the Frobenius image of the expansion of `g` by `p`, so it has
coefficient `(coeff e g)^p` at `p e` and `0` at exponents with an entry prime to `p`. In
`T^J g^p`, the exponent `J' + p e` with `J ≠ J'` leaves, after removing `J`, an entry that is not
divisible by `p`, because two different digits below `p` differ modulo `p`. So only `J = J'`
contributes. The bound comes from the orthonormality of `u` coefficient by coefficient and a
`p`-th root. For the existence, the coefficients of `F` at `J + p e` are expanded in the `p`-basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.GaussField

open Polydisc

section Digits

variable {σ : Type*} [Finite σ] {p : ℕ}

/-- The exponent whose entry at `m` is the digit `J m`. -/
noncomputable def digitExponent (J : σ → Fin p) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (J m : ℕ)

/-- The entries of `digitExponent J` are the digits of `J`. -/
@[simp]
theorem digitExponent_apply (J : σ → Fin p) (m : σ) : digitExponent J m = J m := by
  simp [digitExponent]

/-- The digits `e m mod p` of an exponent `e`. -/
def lowDigits [NeZero p] (e : σ →₀ ℕ) : σ → Fin p :=
  fun m => ⟨e m % p, Nat.mod_lt _ (NeZero.pos p)⟩

variable (p) in
/-- The entrywise quotient `e / p` of an exponent `e`. -/
noncomputable def highPart (e : σ →₀ ℕ) : σ →₀ ℕ :=
  e.mapRange (· / p) (Nat.zero_div p)

/-- An exponent is its digits plus `p` times its quotient by `p`. -/
theorem digitExponent_lowDigits_add [NeZero p] (e : σ →₀ ℕ) :
    digitExponent (lowDigits (p := p) e) + p • highPart p e = e := by
  ext m; simp [lowDigits, highPart, Nat.mod_add_div]

/-- Two digits below `p` that agree modulo `p` after adding a multiple of `p` to one of them are
equal. -/
theorem digit_eq_of_dvd {a b c : ℕ} (ha : a < p) (hb : b < p) (hle : b ≤ a + p * c)
    (hd : p ∣ a + p * c - b) : a = b := by
  obtain ⟨k, hk⟩ := hd
  have h : a + p * c = b + p * k := by rw [← Nat.sub_add_cancel hle, hk, add_comm]
  have h2 : (a + p * c) % p = (b + p * k) % p := by rw [h]
  rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at h2

end Digits

section PowCoeff

variable {σ N : Type*} [Finite σ] [Field N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

/-- In characteristic `p` the coefficient of `g^p` at `p e` is `(coeff e g)^p`. -/
theorem coeff_smul_pow (g : MvPowerSeries σ N) (e : σ →₀ ℕ) :
    coeff (p • e) (g ^ p) = coeff e g ^ p := by
  haveI : ExpChar N p := ExpChar.prime hp.out
  rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map, coeff_expand_smul, frobenius_def]

/-- In characteristic `p` the coefficient of `g^p` vanishes at an exponent with an entry that is
not divisible by `p`. -/
theorem coeff_pow_eq_zero_of_not_dvd (g : MvPowerSeries σ N) {e : σ →₀ ℕ} {m : σ}
    (h : ¬ p ∣ e m) : coeff e (g ^ p) = 0 := by
  haveI : ExpChar N p := ExpChar.prime hp.out
  rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map,
    coeff_expand_of_not_dvd p hp.out.ne_zero g h, map_zero]

/-- The coefficient of `a T^J g^p` at `J' + p e` is `a (coeff e g)^p` if `J = J'`, and `0`
otherwise. -/
theorem coeff_monomial_mul_pow [DecidableEq (σ → Fin p)] (J J' : σ → Fin p) (e : σ →₀ ℕ) (a : N)
    (g : MvPowerSeries σ N) :
    coeff (digitExponent J' + p • e) (monomial (digitExponent J) a * g ^ p) =
      if J = J' then a * coeff e g ^ p else 0 := by
  classical
  rw [coeff_monomial_mul]
  by_cases hJ : J = J'
  · subst hJ
    rw [ite_eq_left le_self_add, ite_eq_left rfl, add_tsub_cancel_left, coeff_smul_pow]
  rw [ite_eq_right hJ]
  split_ifs with hle
  · obtain ⟨m, hm⟩ := Function.ne_iff.1 hJ
    rw [coeff_pow_eq_zero_of_not_dvd g (m := m), mul_zero]
    intro hd
    have hle' := Finsupp.le_def.1 hle m
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      digitExponent_apply] at hle'
    simp only [Finsupp.coe_tsub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, digitExponent_apply] at hd
    exact hm (Fin.ext (digit_eq_of_dvd (J' m).2 (J m).2 hle' hd).symm)
  · rfl

end PowCoeff

section PowerSum

variable {σ τ N : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

variable (p) in
/-- The sum `∑_I ∑_J u^I T^J f_{I,J}^p` over the digit vectors `I : τ → Fin p` and
`J : σ → Fin p`, where `u^I = ∏_i u_i^{I_i}`. -/
noncomputable def pPowerSum (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) :
    MvPowerSeries σ N :=
  ∑ I, ∑ J, monomial (digitExponent J) (∏ i, u i ^ (I i : ℕ)) * f I J ^ p

/-- The coefficient of `pPowerSum p u f` at `J + p e` is `∑_I u^I (coeff e f_{I,J})^p`. -/
theorem coeff_pPowerSum (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N)
    (J : σ → Fin p) (e : σ →₀ ℕ) :
    coeff (digitExponent J + p • e) (pPowerSum p u f) =
      ∑ I, (∏ i, u i ^ (I i : ℕ)) * coeff e (f I J) ^ p := by
  simp only [pPowerSum, map_sum, coeff_monomial_mul_pow]; simp [Finset.sum_ite_eq']

/-- A sum `∑_I ∑_J u^I T^J f_{I,J}^p` of bounded series is bounded. -/
theorem isBoundedSeries_pPowerSum (u : τ → N)
    {f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N} (hf : ∀ I J, IsBoundedSeries (f I J)) :
    IsBoundedSeries (pPowerSum p u f) := by
  show pPowerSum p u f ∈ boundedSeries N σ
  refine Subring.sum_mem _ fun I _ => Subring.sum_mem _ fun J _ => Subring.mul_mem _ ?_
    (Subring.pow_mem _ (hf I J) p)
  rw [← MvPolynomial.coe_monomial]; exact isBoundedSeries_coe _

/-- **The `p`-th power bound.** If `u` is an orthonormal `p`-basis of `N` and
`∑_I ∑_J u^I T^J f_{I,J}^p` is bounded, every `f_{I,J}` is bounded and its sup norm satisfies
`|f_{I,J}|^p ≤ |∑_I ∑_J u^I T^J f_{I,J}^p|`. -/
theorem isBoundedSeries_and_supNorm_pow_le {u : τ → N}
    (hu : IsOrthonormalPBasis p (NormedField.valuation (K := N)) u)
    (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) (hS : IsBoundedSeries (pPowerSum p u f))
    (I₀ : τ → Fin p) (J₀ : σ → Fin p) :
    IsBoundedSeries (f I₀ J₀) ∧ supNorm (f I₀ J₀) ^ p ≤ supNorm (pPowerSum p u f) := by
  haveI : ExpChar N p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨-, -, hind⟩ := (PBasis.isOrthonormalPBasis_iff hp.out.one_lt).1 hu
  set B := supNorm (pPowerSum p u f)
  have hB : 0 ≤ B := supNorm_nonneg _
  have hc : ∀ e, ‖coeff e (f I₀ J₀)‖ ^ p ≤ B := fun e => by
    calc ‖coeff e (f I₀ J₀)‖ ^ p
        ≤ ‖∑ I, coeff e (f I J₀) ^ p * ∏ i, u i ^ (I i : ℕ)‖ :=
          hind (fun I => coeff e (f I J₀)) I₀
      _ = ‖coeff (digitExponent J₀ + p • e) (pPowerSum p u f)‖ := by
          rw [coeff_pPowerSum]; exact congrArg _ (Finset.sum_congr rfl fun I _ => mul_comm _ _)
      _ ≤ B := norm_coeff_le_supNorm hS _
  have hR : 0 ≤ B ^ (p : ℝ)⁻¹ := Real.rpow_nonneg hB _
  have hRp : (B ^ (p : ℝ)⁻¹) ^ p = B := Real.rpow_inv_natCast_pow hB hp0
  have hle : ∀ e, ‖coeff e (f I₀ J₀)‖ ≤ B ^ (p : ℝ)⁻¹ := fun e =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) hR hp0).1 (by rw [hRp]; exact hc e)
  refine ⟨isBoundedSeries_iff.2 ⟨_, hle⟩, ?_⟩
  calc supNorm (f I₀ J₀) ^ p ≤ (B ^ (p : ℝ)⁻¹) ^ p :=
        pow_le_pow_left₀ (supNorm_nonneg _) (supNorm_le hR hle) p
    _ = B := hRp

/-- **Expansion along a `p`-basis.** If `u` is an orthonormal `p`-basis of `N`, every bounded
series `F` is a sum `∑_I ∑_J u^I T^J f_{I,J}^p` of bounded series `f_{I,J}`. -/
theorem exists_eq_pPowerSum {u : τ → N}
    (hu : IsOrthonormalPBasis p (NormedField.valuation (K := N)) u) (F : MvPowerSeries σ N)
    (hF : IsBoundedSeries F) :
    ∃ f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N,
      (∀ I J, IsBoundedSeries (f I J)) ∧ F = pPowerSum p u f := by
  haveI : ExpChar N p := ExpChar.prime hp.out
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨-, hspan, -⟩ := (PBasis.isOrthonormalPBasis_iff hp.out.one_lt).1 hu
  choose a ha using hspan
  let f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N :=
    fun I J e => a (coeff (digitExponent J + p • e) F) I
  have hFf : F = pPowerSum p u f := by
    ext e
    rw [← digitExponent_lowDigits_add (p := p) e, coeff_pPowerSum]
    exact (ha _).trans (Finset.sum_congr rfl fun I _ => mul_comm _ _)
  exact ⟨f, fun I J => (isBoundedSeries_and_supNorm_pow_le hu f (hFf ▸ hF) I J).1, hFf⟩

end PowerSum

end Singularity.GaussField
