/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Valuation.Basic

/-!
# The coefficients of a translation

Let `R` be a commutative ring with a valuation `v` with values in `Γ₀`, let `t : R` and let `ε : Γ₀`. Let `g = c * ∏ ρ ∈ s, (X - ρ)` for a constant `c` and a finite multiset `s` of roots, and let `ε ≤ v (t - ρ)` for each root `ρ`. This file proves that the coefficients of the translation `g (X + t)` satisfy `v (coeff n) * ε ^ n ≤ v (g t)`. The coefficient of `X ^ n` in `g (X + t)` is the Hasse derivative `(D^n g) (t)`. So `v ((D^n g) (t)) * ε ^ n ≤ v (g t)`. In words: if `t` is at distance at least `ε` from each root of `g`, then the value of the `n`-th Hasse derivative at `t` is at most the value of `g` at `t` divided by `ε ^ n`.

The statement is Lemma 6.16.21 of Volume 9 of the handbook (Section 6.16), in abstract form. The valuations are multiplicative, as in the other files of the repository. So the additive hypothesis on the distance from `t` to the roots is the hypothesis `ε ≤ v (t - ρ)` here, and a larger value here is a smaller additive value of the handbook.

## Main results

* `Singularity.valuation_coeff_multiset_prod_X_add_C_mul_pow_le`: the core. For a finite multiset `s` of elements of `R` with `ε ≤ v a` for each `a ∈ s`, the coefficients of `∏ a ∈ s, (X + a)` satisfy `v (coeff n) * ε ^ n ≤ ∏ a ∈ s, v a`.
* `Singularity.valuation_taylor_coeff_mul_pow_le`: for `g = C c * ∏ ρ ∈ s, (X - ρ)` with `ε ≤ v (t - ρ)` for each `ρ ∈ s`, the bound `v ((taylor t g).coeff n) * ε ^ n ≤ v (g t)`.
* `Singularity.valuation_eval_hasseDeriv_mul_pow_le`: the same bound with the Hasse derivative, `v ((D^n g) (t)) * ε ^ n ≤ v (g t)`.
* `Singularity.valuation_eval_hasseDeriv_mul_pow_le_of_splits`: the same bound for a polynomial `g` over a domain that splits, with the hypothesis on each root of `g`.
* `Singularity.valuation_aeval_hasseDeriv_mul_pow_le_of_splits`: the same bound for a polynomial `g` over `K` that splits over an algebra `L` that is a domain, with a valuation on `L` and the hypothesis on each root of `g` in `L`.
* `Singularity.valuation_eval_hasseDeriv_le_mul_inv_pow` and `Singularity.valuation_aeval_hasseDeriv_le_mul_inv_pow_of_splits`: the forms with an inverse, `v ((D^n g) (t)) ≤ v (g t) * (ε⁻¹) ^ n` for `ε ≠ 0`, when `Γ₀` is a group with zero.

## The proof

The core is an induction on the multiset `s`. For `s = 0` the polynomial is `1`. Its coefficient at `0` is `1`, and both sides are `1`. Its other coefficients are `0`, and the left side is `0`. For the step, let the product be `(X + C a) * q`. The coefficient at `0` is `a * q.coeff 0`, and the induction hypothesis at `0` gives the bound. The coefficient at `n + 1` is `q.coeff n + a * q.coeff (n + 1)`. The value of a sum is at most the larger value of the two terms. For the first term, the induction hypothesis at `n` and `ε ≤ v a` give `v (q.coeff n) * ε ^ n * ε ≤ P * v a`, with `P` the product of the values over `s`. For the second term, the induction hypothesis at `n + 1` gives `v a * v (q.coeff (n + 1)) * ε ^ (n + 1) ≤ v a * P`.

For the translation, `taylor t` is multiplicative, fixes constants and sends `X` to `X + C t`. So `taylor t (X - C ρ) = X + C (t - ρ)`, and `taylor t g = C c * ∏ ρ ∈ s, (X + C (t - ρ))`. The core applies to the multiset of the `t - ρ`. Also `g t = c * ∏ ρ ∈ s, (t - ρ)`, and the value of a product is the product of the values. The factor `v c` multiplies both sides. The form with the Hasse derivative follows from `Polynomial.taylor_coeff`. For a polynomial that splits, `g = C a * ∏ (X - ρ)` over the roots of `g`, with `a` the leading coefficient. For a polynomial over `K`, the value `aeval t g` is the value at `t` of the image of `g` in `L[X]`, and the Hasse derivative commutes with this image.

## The choices

* The product is written `(s.map fun ρ => X - C ρ).prod` for a multiset `s`, as in Mathlib. A root of multiplicity `m` appears `m` times in `s`.
* The bound is stated as `v (coeff n) * ε ^ n ≤ v (g t)`, so that no division is needed and `ε = 0` is allowed. The form with `ε⁻¹` needs a group with zero and `ε ≠ 0`.
* The core and the product forms need only a commutative ring and a linearly ordered commutative monoid with zero. No field is needed. The forms for a polynomial that splits need a domain, because the roots of a polynomial are defined over a domain.
* For a polynomial over `K` that splits over `L`, the hypothesis is on each root of `g` in `L`, stated as `∀ ρ : L, aeval ρ g = 0 → ε ≤ v (t - ρ)`. The polynomial `g` may be `0`, and then both sides are `0`.

## What is not proved

* The module is algebra. It does not construct a complete field, a Newton polygon or a distance, and it does not prove the statements of Section 6.16 of the handbook that use this lemma.
* The module does not prove a statement on resolution of singularities. Problem 6.11.13 of the handbook stays open, and this file does not prove a part of a proof of it.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 6.16, Lemma 6.16.21.
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 2.1.
-/

namespace Singularity

open Polynomial

section Monoid

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀] {v : Valuation R Γ₀}

/-- **valuation_coeff_X_add_C_mul_mul_pow_le.** The step of the induction. If `v (q.coeff m) * ε ^ m ≤ P` for each `m` and `ε ≤ v a`, then `v (((X + C a) * q).coeff n) * ε ^ n ≤ v a * P` for each `n`. -/
theorem valuation_coeff_X_add_C_mul_mul_pow_le {q : R[X]} {a : R} {ε P : Γ₀}
    (hq : ∀ m, v (q.coeff m) * ε ^ m ≤ P) (ha : ε ≤ v a) (n : ℕ) :
    v (((X + C a) * q).coeff n) * ε ^ n ≤ v a * P := by
  rw [add_mul]
  cases n with
  | zero =>
    rw [coeff_add, coeff_X_mul_zero, coeff_C_mul, zero_add, pow_zero, mul_one, Valuation.map_mul]
    have h0 := hq 0
    rw [pow_zero, mul_one] at h0
    exact mul_le_mul_right h0 (v a)
  | succ n =>
    rw [coeff_add, coeff_X_mul, coeff_C_mul]
    have h1 : v (q.coeff n) * ε ^ (n + 1) ≤ v a * P := by
      rw [pow_succ, ← mul_assoc, mul_comm (v a)]
      exact mul_le_mul' (hq n) ha
    have h2 : v (a * q.coeff (n + 1)) * ε ^ (n + 1) ≤ v a * P := by
      rw [Valuation.map_mul, mul_assoc]
      exact mul_le_mul_right (hq (n + 1)) (v a)
    rcases le_max_iff.1 (Valuation.map_add v (q.coeff n) (a * q.coeff (n + 1))) with h3 | h3
    · exact (mul_le_mul_left h3 _).trans h1
    · exact (mul_le_mul_left h3 _).trans h2

/-- **valuation_coeff_multiset_prod_X_add_C_mul_pow_le.** The core of Lemma 6.16.21 of Volume 9 of the handbook. Let `s` be a finite multiset of elements of `R` with `ε ≤ v a` for each `a ∈ s`. Then each coefficient of `∏ a ∈ s, (X + a)` satisfies `v (coeff n) * ε ^ n ≤ ∏ a ∈ s, v a`. -/
theorem valuation_coeff_multiset_prod_X_add_C_mul_pow_le (s : Multiset R) {ε : Γ₀}
    (hs : ∀ a ∈ s, ε ≤ v a) (n : ℕ) :
    v ((s.map fun a => X + C a).prod.coeff n) * ε ^ n ≤ (s.map v).prod := by
  suffices H : ∀ s' : Multiset R, (∀ a ∈ s', ε ≤ v a) →
      ∀ m : ℕ, v ((s'.map fun a => X + C a).prod.coeff m) * ε ^ m ≤ (s'.map v).prod from
    H s hs n
  intro s'
  induction s' using Multiset.induction_on with
  | empty =>
    intro _ m
    simp only [Multiset.map_zero, Multiset.prod_zero]
    by_cases hm : m = 0
    · subst hm
      simp only [coeff_one_zero, Valuation.map_one, pow_zero, mul_one, le_refl]
    · rw [coeff_one, if_neg hm, Valuation.map_zero, zero_mul]
      exact zero_le
  | cons a s' ih =>
    intro hs' m
    have ht : ∀ b ∈ s', ε ≤ v b := fun b hb => hs' b (Multiset.mem_cons_of_mem hb)
    have ha : ε ≤ v a := hs' a (Multiset.mem_cons_self a s')
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact valuation_coeff_X_add_C_mul_mul_pow_le (ih ht) ha m

/-- **taylor_multiset_prod_X_sub_C.** The translation of a product of linear factors. For `t : R` and a finite multiset `s`, `taylor t (∏ ρ ∈ s, (X - ρ)) = ∏ ρ ∈ s, (X + (t - ρ))`. -/
theorem taylor_multiset_prod_X_sub_C (t : R) (s : Multiset R) :
    taylor t (s.map fun ρ => X - C ρ).prod =
      ((s.map fun ρ => t - ρ).map fun a => X + C a).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [taylor_one, C_1]
  | cons ρ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [taylor_mul, ih, map_sub (taylor t) X (C ρ), taylor_X, taylor_C, C_sub,
      add_sub_assoc]

/-- **eval_multiset_prod_X_sub_C_eq.** The value at `t` of a product of linear factors. For `t : R` and a finite multiset `s`, the value of `∏ ρ ∈ s, (X - ρ)` at `t` is `∏ ρ ∈ s, (t - ρ)`. -/
theorem eval_multiset_prod_X_sub_C_eq (t : R) (s : Multiset R) :
    (s.map fun ρ => X - C ρ).prod.eval t = (s.map fun ρ => t - ρ).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, eval_one]
  | cons ρ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [eval_mul, eval_sub, eval_X, eval_C, ih]

/-- **valuation_taylor_coeff_mul_pow_le.** Lemma 6.16.21 of Volume 9 of the handbook, the form with the translation. Let `g = C c * ∏ ρ ∈ s, (X - ρ)`, and let `ε ≤ v (t - ρ)` for each `ρ ∈ s`. Then each coefficient of `taylor t g` satisfies `v (coeff n) * ε ^ n ≤ v (g t)`. -/
theorem valuation_taylor_coeff_mul_pow_le (c t : R) (s : Multiset R) {ε : Γ₀}
    (hs : ∀ ρ ∈ s, ε ≤ v (t - ρ)) (n : ℕ) :
    v ((taylor t (C c * (s.map fun ρ => X - C ρ).prod)).coeff n) * ε ^ n ≤
      v ((C c * (s.map fun ρ => X - C ρ).prod).eval t) := by
  have hs' : ∀ a ∈ s.map (fun ρ => t - ρ), ε ≤ v a := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 ha
    exact hs ρ hρ
  rw [taylor_mul, taylor_C, taylor_multiset_prod_X_sub_C, coeff_C_mul, eval_mul, eval_C,
    eval_multiset_prod_X_sub_C_eq, Valuation.map_mul, Valuation.map_mul, map_multiset_prod v,
    mul_assoc]
  exact mul_le_mul_right
    (valuation_coeff_multiset_prod_X_add_C_mul_pow_le (s.map fun ρ => t - ρ) hs' n) (v c)

/-- **valuation_eval_hasseDeriv_mul_pow_le.** Lemma 6.16.21 of Volume 9 of the handbook, the form with the Hasse derivative. Let `g = C c * ∏ ρ ∈ s, (X - ρ)`, and let `ε ≤ v (t - ρ)` for each `ρ ∈ s`. Then `v ((D^n g) (t)) * ε ^ n ≤ v (g t)` for the `n`-th Hasse derivative `D^n g`. -/
theorem valuation_eval_hasseDeriv_mul_pow_le (c t : R) (s : Multiset R) {ε : Γ₀}
    (hs : ∀ ρ ∈ s, ε ≤ v (t - ρ)) (n : ℕ) :
    v ((hasseDeriv n (C c * (s.map fun ρ => X - C ρ).prod)).eval t) * ε ^ n ≤
      v ((C c * (s.map fun ρ => X - C ρ).prod).eval t) := by
  rw [← taylor_coeff]
  exact valuation_taylor_coeff_mul_pow_le c t s hs n

/-- **valuation_eval_hasseDeriv_mul_pow_le_of_splits.** Lemma 6.16.21 of Volume 9 of the handbook for a polynomial that splits. Let `R` be a domain, let `g` split over `R`, and let `ε ≤ v (t - ρ)` for each root `ρ` of `g`. Then `v ((D^n g) (t)) * ε ^ n ≤ v (g t)`. -/
theorem valuation_eval_hasseDeriv_mul_pow_le_of_splits [IsDomain R] {g : R[X]} (hg : g.Splits)
    {t : R} {ε : Γ₀} (hr : ∀ ρ, g.IsRoot ρ → ε ≤ v (t - ρ)) (n : ℕ) :
    v ((hasseDeriv n g).eval t) * ε ^ n ≤ v (g.eval t) := by
  rw [hg.eq_prod_roots]
  exact valuation_eval_hasseDeriv_mul_pow_le g.leadingCoeff t g.roots
    (fun ρ hρ => hr ρ (isRoot_of_mem_roots hρ)) n

/-- **valuation_aeval_hasseDeriv_mul_pow_le_of_splits.** Lemma 6.16.21 of Volume 9 of the handbook for a polynomial over `K` that splits over `L`. Let `L` be a domain and a `K`-algebra with a valuation `v`, let `g : K[X]` split over `L`, and let `ε ≤ v (t - ρ)` for each root `ρ` of `g` in `L`. Then `v ((D^n g) (t)) * ε ^ n ≤ v (g t)`. -/
theorem valuation_aeval_hasseDeriv_mul_pow_le_of_splits {K L : Type*} [CommRing K] [CommRing L]
    [IsDomain L] [Algebra K L] {w : Valuation L Γ₀} {g : K[X]}
    (hg : (g.map (algebraMap K L)).Splits) {t : L} {ε : Γ₀}
    (hr : ∀ ρ : L, aeval ρ g = 0 → ε ≤ w (t - ρ)) (n : ℕ) :
    w (aeval t (hasseDeriv n g)) * ε ^ n ≤ w (aeval t g) := by
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← hasseDeriv_map]
  exact valuation_eval_hasseDeriv_mul_pow_le_of_splits hg
    (fun ρ hρ => hr ρ (by rw [← eval_map_algebraMap]; exact hρ)) n

end Monoid

section Group

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **le_mul_inv_pow_of_mul_pow_le.** In a linearly ordered commutative group with zero, if `ε ≠ 0` and `x * ε ^ n ≤ y`, then `x ≤ y * (ε⁻¹) ^ n`. -/
theorem le_mul_inv_pow_of_mul_pow_le {x y ε : Γ₀} (hε : ε ≠ 0) {n : ℕ} (h : x * ε ^ n ≤ y) :
    x ≤ y * ε⁻¹ ^ n :=
  calc x = x * ε ^ n * (ε ^ n)⁻¹ := (mul_inv_cancel_right₀ (pow_ne_zero n hε) x).symm
    _ ≤ y * (ε ^ n)⁻¹ := mul_le_mul_left h _
    _ = y * ε⁻¹ ^ n := by rw [inv_pow]

/-- **valuation_eval_hasseDeriv_le_mul_inv_pow.** Lemma 6.16.21 of Volume 9 of the handbook, the form with an inverse. Let `g = C c * ∏ ρ ∈ s, (X - ρ)`, let `ε ≠ 0`, and let `ε ≤ v (t - ρ)` for each `ρ ∈ s`. Then `v ((D^n g) (t)) ≤ v (g t) * (ε⁻¹) ^ n`. -/
theorem valuation_eval_hasseDeriv_le_mul_inv_pow {R : Type*} [CommRing R] {v : Valuation R Γ₀}
    (c t : R) (s : Multiset R) {ε : Γ₀} (hε : ε ≠ 0) (hs : ∀ ρ ∈ s, ε ≤ v (t - ρ)) (n : ℕ) :
    v ((hasseDeriv n (C c * (s.map fun ρ => X - C ρ).prod)).eval t) ≤
      v ((C c * (s.map fun ρ => X - C ρ).prod).eval t) * ε⁻¹ ^ n :=
  le_mul_inv_pow_of_mul_pow_le hε (valuation_eval_hasseDeriv_mul_pow_le c t s hs n)

/-- **valuation_aeval_hasseDeriv_le_mul_inv_pow_of_splits.** Lemma 6.16.21 of Volume 9 of the handbook for a polynomial over `K` that splits over `L`, the form with an inverse. Let `g : K[X]` split over `L`, let `ε ≠ 0`, and let `ε ≤ v (t - ρ)` for each root `ρ` of `g` in `L`. Then `v ((D^n g) (t)) ≤ v (g t) * (ε⁻¹) ^ n`. -/
theorem valuation_aeval_hasseDeriv_le_mul_inv_pow_of_splits {K L : Type*} [CommRing K]
    [CommRing L] [IsDomain L] [Algebra K L] {w : Valuation L Γ₀} {g : K[X]}
    (hg : (g.map (algebraMap K L)).Splits) {t : L} {ε : Γ₀} (hε : ε ≠ 0)
    (hr : ∀ ρ : L, aeval ρ g = 0 → ε ≤ w (t - ρ)) (n : ℕ) :
    w (aeval t (hasseDeriv n g)) ≤ w (aeval t g) * ε⁻¹ ^ n :=
  le_mul_inv_pow_of_mul_pow_le hε (valuation_aeval_hasseDeriv_mul_pow_le_of_splits hg hr n)

end Group

end Singularity
