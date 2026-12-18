/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Substituting a power for one variable

This file is part of item R-W of the plan for Statement F (issue #1434). Fix a variable `X_i` and
an integer `p > 0`. The substitution `X_i ↦ X_i^p`, which fixes the other variables, sends the
monomial `X^J` to `X^J'`, where the stretched exponent `J'` agrees with `J` away from `i` and has
entry `p J_i` at `i`. Stretching is injective, and its image is the set of exponents whose entry
at `i` is divisible by `p`. So the coefficient of `f(X_i^p)` at `J'` is the coefficient of `f` at
`J`, and every other coefficient of `f(X_i^p)` vanishes.

The substitution is written as in `Singularity.LineFlows.exists_pthRootChart`, so the series
built there is a substitution by `powVarSubst`.

## Main results

* `Singularity.Polydisc.powVarSubst`: the substitution `X_i ↦ X_i^p`.
* `Singularity.Polydisc.stretchExp`: the stretched exponent, with `stretchExp_injective` and
  `exists_stretchExp_eq_iff`, which describes its image.
* `Singularity.Polydisc.prod_powVarSubst_pow`: the substitution sends `X^J` to `X^J'`.
* `Singularity.Polydisc.coeff_stretchExp_subst_powVarSubst` and
  `Singularity.Polydisc.coeff_subst_powVarSubst_of_not_dvd`: the coefficients of `f(X_i^p)`.

## Proof

Each factor `X_s^(J_s)` goes to a single monomial; induction on `J` multiplies them out, since
stretching is additive. The coefficients follow from Mathlib's `MvPowerSeries.coeff_subst`, whose
sum has a single term at a stretched exponent and none elsewhere.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Polydisc

variable {R σ : Type*} [CommRing R] [DecidableEq σ] (p : ℕ) (i : σ)

/-- The substitution `X_i ↦ X_i^p` that fixes the other variables. -/
noncomputable def powVarSubst : σ → MvPowerSeries σ R :=
  fun m => if m = i then X m ^ p else X m

/-- The exponent `J` with its entry at `i` multiplied by `p`. -/
noncomputable def stretchExp (J : σ →₀ ℕ) : σ →₀ ℕ :=
  J.update i (p * J i)

variable {p i}

@[simp]
theorem powVarSubst_self : powVarSubst (R := R) p i i = X i ^ p := by
  simp [powVarSubst]

theorem powVarSubst_of_ne {m : σ} (hm : m ≠ i) : powVarSubst (R := R) p i m = X m := by
  simp [powVarSubst, hm]

theorem stretchExp_apply (J : σ →₀ ℕ) (t : σ) :
    stretchExp p i J t = if t = i then p * J i else J t := by
  rw [stretchExp, Finsupp.update_apply]

@[simp]
theorem stretchExp_self (J : σ →₀ ℕ) : stretchExp p i J i = p * J i := by
  simp [stretchExp_apply]

theorem stretchExp_of_ne (J : σ →₀ ℕ) {t : σ} (ht : t ≠ i) : stretchExp p i J t = J t := by
  simp [stretchExp_apply, ht]

/-- Stretching the zero exponent gives zero. -/
@[simp]
theorem stretchExp_zero : stretchExp p i (0 : σ →₀ ℕ) = 0 := by
  ext t
  simp [stretchExp_apply]

/-- Stretching is additive. -/
theorem stretchExp_add (J K : σ →₀ ℕ) :
    stretchExp p i (J + K) = stretchExp p i J + stretchExp p i K := by
  ext t
  simp only [stretchExp_apply, Finsupp.add_apply]
  split_ifs <;> simp [mul_add]

/-- Stretching a single exponent at `i` multiplies it by `p`. -/
theorem stretchExp_single_self (e : ℕ) :
    stretchExp p i (Finsupp.single i e) = Finsupp.single i (p * e) := by
  ext t
  by_cases ht : t = i
  · simp [ht]
  · simp [stretchExp_of_ne _ ht, Finsupp.single_eq_of_ne ht]

/-- Stretching does not change a single exponent away from `i`. -/
theorem stretchExp_single_of_ne {s : σ} (hs : s ≠ i) (e : ℕ) :
    stretchExp p i (Finsupp.single s e) = Finsupp.single s e := by
  ext t
  by_cases ht : t = i
  · subst ht
    simp [Finsupp.single_eq_of_ne' hs]
  · rw [stretchExp_of_ne _ ht]

/-- For `p ≠ 0`, stretching is injective. -/
theorem stretchExp_injective (hp : p ≠ 0) : Function.Injective (stretchExp (σ := σ) p i) := by
  intro J K h
  ext t
  have ht := DFunLike.congr_fun h t
  by_cases hti : t = i
  · subst hti
    rw [stretchExp_self, stretchExp_self] at ht
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) ht
  · rwa [stretchExp_of_ne _ hti, stretchExp_of_ne _ hti] at ht

/-- An exponent is stretched exactly when its entry at `i` is divisible by `p`. -/
theorem exists_stretchExp_eq_iff {K : σ →₀ ℕ} :
    (∃ J, stretchExp p i J = K) ↔ p ∣ K i := by
  constructor
  · rintro ⟨J, rfl⟩
    rw [stretchExp_self]
    exact dvd_mul_right p (J i)
  · rintro ⟨c, hc⟩
    refine ⟨K.update i c, ?_⟩
    ext t
    by_cases hti : t = i
    · subst hti
      simp [hc]
    · simp [stretchExp_of_ne _ hti, Finsupp.update_apply, hti]

/-- For `p > 1`, the exponent of `X_i` itself is not stretched. -/
theorem stretchExp_ne_single_self (hp : 1 < p) (J : σ →₀ ℕ) :
    stretchExp p i J ≠ Finsupp.single i 1 := by
  intro h
  have h1 := (exists_stretchExp_eq_iff (p := p) (i := i)).1 ⟨J, h⟩
  rw [Finsupp.single_eq_same, Nat.dvd_one] at h1
  omega

/-- For `p ≠ 0`, the substituted variables have no constant terms. -/
theorem constantCoeff_powVarSubst (hp : p ≠ 0) (m : σ) :
    constantCoeff (powVarSubst (R := R) p i m) = 0 := by
  unfold powVarSubst
  split_ifs <;> simp [zero_pow hp]

/-- For `p ≠ 0` and finitely many variables, `X_i ↦ X_i^p` is a valid substitution. -/
theorem hasSubst_powVarSubst [Finite σ] (hp : p ≠ 0) : HasSubst (powVarSubst (R := R) p i) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_powVarSubst hp)

/-- A power of one substituted variable is the monomial of the stretched exponent. -/
theorem powVarSubst_pow (s : σ) (e : ℕ) :
    powVarSubst (R := R) p i s ^ e = monomial (stretchExp p i (Finsupp.single s e)) 1 := by
  by_cases hs : s = i
  · subst hs
    rw [powVarSubst_self, ← pow_mul, X_pow_eq, stretchExp_single_self]
  · rw [powVarSubst_of_ne hs, X_pow_eq, stretchExp_single_of_ne hs]

/-- The substitution sends the monomial `X^J` to the monomial of the stretched exponent. -/
theorem prod_powVarSubst_pow (J : σ →₀ ℕ) :
    (J.prod fun s e => powVarSubst (R := R) p i s ^ e) = monomial (stretchExp p i J) 1 := by
  induction J using Finsupp.induction with
  | zero => simp [monomial_zero_one]
  | single_add s e J _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s e => powVarSubst (R := R) p i s ^ e) (pow_zero _), ih,
      powVarSubst_pow, monomial_mul_monomial, mul_one, stretchExp_add]

/-- The coefficient of `f(X_i^p)` at a stretched exponent `J'` is the coefficient of `f` at `J`. -/
theorem coeff_stretchExp_subst_powVarSubst [Finite σ] (hp : p ≠ 0) (f : MvPowerSeries σ R)
    (J : σ →₀ ℕ) : coeff (stretchExp p i J) (subst (powVarSubst p i) f) = coeff J f := by
  rw [coeff_subst (hasSubst_powVarSubst (R := R) hp), finsum_eq_single _ J]
  · rw [prod_powVarSubst_pow, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rw [prod_powVarSubst_pow, coeff_monomial_ne ((stretchExp_injective hp).ne hd).symm, smul_zero]

/-- The coefficients of `f(X_i^p)` vanish at the exponents that are not stretched. -/
theorem coeff_subst_powVarSubst_of_forall_ne [Finite σ] (hp : p ≠ 0) (f : MvPowerSeries σ R)
    {K : σ →₀ ℕ} (hK : ∀ J, stretchExp p i J ≠ K) :
    coeff K (subst (powVarSubst (R := R) p i) f) = 0 := by
  have h0 : ∀ J, coeff J f • coeff K (J.prod fun s e => powVarSubst (R := R) p i s ^ e) = 0 :=
    fun J => by rw [prod_powVarSubst_pow, coeff_monomial_ne (hK J).symm, smul_zero]
  rw [coeff_subst (hasSubst_powVarSubst (R := R) hp), finsum_congr h0, finsum_zero]

/-- The coefficients of `f(X_i^p)` vanish at the exponents whose entry at `i` is prime to `p`. -/
theorem coeff_subst_powVarSubst_of_not_dvd [Finite σ] (hp : p ≠ 0) (f : MvPowerSeries σ R)
    {K : σ →₀ ℕ} (hK : ¬ p ∣ K i) : coeff K (subst (powVarSubst (R := R) p i) f) = 0 :=
  coeff_subst_powVarSubst_of_forall_ne hp f fun J hJ => hK (exists_stretchExp_eq_iff.1 ⟨J, hJ⟩)

end Singularity.Polydisc
