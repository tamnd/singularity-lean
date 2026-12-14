/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.ArcPoint

/-!
# The truncated exponential is not a ring map

This file proves Example 18.1.1 of Volume 10. Let `k` be a field of characteristic `p`, `K = k(x)` and `D = d/dx`. Then `D^p = 0` on `K`; the truncated exponential `E(g) = ∑_{m < p} D^m(g) t^m / m!` is not multiplicative, since `E(x^{p-1}) E(x) = (x + t)^p = x^p + t^p` while `E(x^p) = x^p`; and the coefficient `D^{(p)}` of `t^p` in the translation `τ(g)(t) = g(x + t)` agrees with no operator `∑_i c_i D^i`, `c_i ∈ K`.

`D` is the derivation `∂_Y = τ_1` of `Singularity.RatFuncTranslation.derivY`. The proof that `D^p = 0` goes through the translation instead of the Leibniz formula for `D^p`: for an iterative Hasse-Schmidt map `θ_1^n = n! θ_n` (`Singularity.HasseSchmidtMap.IsIterative.iterate_coeff_one`), and `p! = 0` in `K`. The same identity gives `D^m / m! = τ_m` for `m < p`, so `E(g)` is the truncation of `τ(g)` below `t^p` (`Singularity.RatFuncTranslation.coeff_truncExp`), and `E(x^{p-1}) E(x) = τ(x^{p-1}) τ(x) = τ(x^p)` has coefficient `1` at `t^p`.

The identity `D^{(l)} D^{(m)} = C(m + l, m) D^{(m + l)}` is `Singularity.RatFuncTranslation.translation_isIterative`. The table of `τ(x^j)` for `p = 3` and the consequences of Lucas' theorem, `D^{(m)} = ∏_e (D^{(p^e)})^{m_e} / m_e!`, are not formalized here.

## Main definitions

* `Singularity.RatFuncTranslation.truncExp`: the truncated exponential `E(g) = ∑_{m < p} D^m(g) t^m / m!`.

## Main results

* `Singularity.HasseSchmidtMap.IsIterative.iterate_coeff_one`: `θ_1^n = n! θ_n` for an iterative map.
* `Singularity.HasseSchmidtMap.IsIterative.iterate_coeff_one_eq_zero`: `θ_1^p = 0` in characteristic `p`.
* `Singularity.RatFuncTranslation.iterate_derivY_eq_zero`: Example 18.1.1, `D^p = 0` on `k(x)`.
* `Singularity.RatFuncTranslation.truncExp_mul_ne`: Example 18.1.1, `E(x^{p-1}) E(x) ≠ E(x^p)`.
* `Singularity.RatFuncTranslation.translation_coeff_X_pow_self`: Example 18.1.1, `D^{(p)}(x^p) = 1`.
* `Singularity.RatFuncTranslation.not_forall_sum_iterate_derivY_eq`: Example 18.1.1, no operator `∑_i c_i D^i` agrees with `D^{(p)}`.
-/

open Polynomial

namespace Singularity

namespace HasseSchmidtMap

variable {K : Type*} [CommRing K] {θ : HasseSchmidtMap K}

/-- For an iterative Hasse-Schmidt map, `θ_1^n = n! θ_n`. -/
theorem IsIterative.iterate_coeff_one (h : θ.IsIterative) (n : ℕ) (g : K) :
    (θ.coeff 1)^[n] g = (n.factorial : K) * θ.coeff n g := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_apply]
  | succ n ih =>
    have h1 := h 1 n g
    rw [add_comm 1 n, Nat.choose_succ_self_right] at h1
    have hs : ∀ x : K, θ.coeff 1 ((n.factorial : K) * x) = n.factorial * θ.coeff 1 x :=
      fun x => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [show (θ.coeff 1)^[n + 1] g = θ.coeff 1 ((θ.coeff 1)^[n] g) from
      Function.iterate_succ_apply' _ n g, ih, hs, h1, Nat.factorial_succ]
    push_cast
    ring

/-- In characteristic `p`, an iterative Hasse-Schmidt map has `θ_1^p = p! θ_p = 0`. -/
theorem IsIterative.iterate_coeff_one_eq_zero (h : θ.IsIterative) (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] (g : K) : (θ.coeff 1)^[p] g = 0 := by
  rw [h.iterate_coeff_one, (CharP.cast_eq_zero_iff K p _).2
    (Nat.dvd_factorial hp.out.pos le_rfl), zero_mul]

end HasseSchmidtMap

namespace RatFuncTranslation

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

omit hp in
/-- `n = 0` in `k(x)` exactly when `p ∣ n`. -/
theorem natCast_eq_zero_iff (n : ℕ) : (n : RatFunc F) = 0 ↔ p ∣ n := by
  rw [← map_natCast (algebraMap F (RatFunc F)),
    map_eq_zero_iff _ (algebraMap F (RatFunc F)).injective, CharP.cast_eq_zero_iff F p]

theorem coe_derivY : ⇑(derivY (F := F)) = ⇑(translation.coeff 1) :=
  funext derivY_apply

/-- Example 18.1.1: `D^p = 0` on `k(x)`. -/
theorem iterate_derivY_eq_zero (g : RatFunc F) : (derivY (F := F))^[p] g = 0 := by
  rw [coe_derivY, translation_isIterative.iterate_coeff_one,
    (natCast_eq_zero_iff p _).2 (Nat.dvd_factorial hp.out.pos le_rfl), zero_mul]

/-- Example 18.1.1: the truncated exponential `E(g) = ∑_{m < p} D^m(g) t^m / m!`. -/
noncomputable def truncExp (g : RatFunc F) : PowerSeries (RatFunc F) :=
  PowerSeries.mk fun m => if m < p then ((m.factorial : RatFunc F))⁻¹ * (derivY (F := F))^[m] g
    else 0

/-- The coefficients of `E(g)` are those of `τ(g)` below `t^p`, since `D^m / m! = τ_m` for `m < p`. -/
theorem coeff_truncExp (g : RatFunc F) (m : ℕ) :
    PowerSeries.coeff m (truncExp p g) = if m < p then translation.coeff m g else 0 := by
  rw [truncExp, PowerSeries.coeff_mk]
  split_ifs with hm
  · have hf : (m.factorial : RatFunc F) ≠ 0 := fun h0 =>
      absurd ((hp.out.dvd_factorial).1 ((natCast_eq_zero_iff p _).1 h0)) (not_le.2 hm)
    rw [coe_derivY, translation_isIterative.iterate_coeff_one, inv_mul_cancel_left₀ hf]
  · rfl

/-- `E(g) = τ(g)` when `τ_m g = 0` for `m ≥ p`. -/
theorem truncExp_eq_translate {g : RatFunc F} (hg : ∀ m, p ≤ m → translation.coeff m g = 0) :
    truncExp p g = translate g := by
  ext m
  rw [coeff_truncExp]
  split_ifs with hm
  · rfl
  · exact (hg m (not_lt.1 hm)).symm

/-- On a polynomial of degree `< m`, the coefficient `τ_m` vanishes. -/
theorem translation_coeff_algebraMap_eq_zero {P : F[X]} {m : ℕ} (hm : P.natDegree < m) :
    translation.coeff m (algebraMap F[X] (RatFunc F) P) = 0 := by
  rw [translation_coeff_algebraMap, hasseDeriv_eq_zero_of_lt_natDegree P m hm, map_zero]

/-- Example 18.1.1: `D^{(n)}(x^n) = 1`. -/
theorem translation_coeff_X_pow_self (n : ℕ) :
    translation.coeff n (algebraMap F[X] (RatFunc F) (X ^ n)) = 1 := by
  rw [translation_coeff_algebraMap]
  have hd : (hasseDeriv n (X ^ n : F[X])).natDegree ≤ 0 := by
    have := natDegree_hasseDeriv_le (X ^ n : F[X]) n
    rw [natDegree_X_pow, Nat.sub_self] at this
    exact this
  rw [eq_C_of_natDegree_le_zero hd, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
    one_mul, coeff_X_pow_self, map_one, map_one]

/-- Example 18.1.1: the truncated exponential is not multiplicative, `E(x^{p-1}) E(x) ≠ E(x^p)`. The left side is `τ(x^p) = x^p + t^p`, the right side has no term in `t^p`. -/
theorem truncExp_mul_ne :
    truncExp p (algebraMap F[X] (RatFunc F) (X ^ (p - 1))) *
        truncExp p (algebraMap F[X] (RatFunc F) X) ≠
      truncExp p (algebraMap F[X] (RatFunc F) (X ^ p)) := by
  have hp2 := hp.out.two_le
  intro h
  rw [truncExp_eq_translate p fun m hm => translation_coeff_algebraMap_eq_zero (by
      rw [natDegree_X_pow]; omega),
    truncExp_eq_translate p fun m hm => translation_coeff_algebraMap_eq_zero (by
      rw [natDegree_X]; omega),
    ← map_mul, ← map_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le] at h
  have h' := congrArg (PowerSeries.coeff p) h
  rw [coeff_truncExp, ite_eq_right (lt_irrefl p)] at h'
  have h1 := translation_coeff_X_pow_self (F := F) p
  rw [HasseSchmidtMap.coeff_apply, translation_toRingHom] at h1
  rw [h1] at h'
  exact one_ne_zero h'

/-- If `D g = 0`, an operator `∑_{i < n} c_i D^i` acts on `g` as multiplication by `c_0`. -/
theorem sum_iterate_derivY_of_eq_zero {g : RatFunc F} (hg : derivY g = 0) (n : ℕ)
    (c : ℕ → RatFunc F) :
    ∑ i ∈ Finset.range n, c i * (derivY (F := F))^[i] g =
      (∑ i ∈ Finset.range n, c i * if i = 0 then 1 else 0) * g := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with _ | i
  · simp
  · show c (i + 1) * (derivY (F := F))^[i] (derivY g) = _
    rw [hg, iterate_map_zero]
    simp

omit hp in
theorem derivY_X_pow_self : derivY (algebraMap F[X] (RatFunc F) (X ^ p)) = 0 := by
  rw [map_pow, Derivation.leibniz_pow, nsmul_eq_mul, (natCast_eq_zero_iff p p).2 dvd_rfl,
    zero_mul]

/-- Example 18.1.1: no operator `P(D) = ∑_i c_i D^i` with `c_i ∈ k(x)` agrees with `D^{(p)}`. Both sides would agree on `1` and on `x^p`, which `D` kills, but `D^{(p)} 1 = 0` and `D^{(p)} x^p = 1`. -/
theorem not_forall_sum_iterate_derivY_eq (n : ℕ) (c : ℕ → RatFunc F) :
    ¬ ∀ g, ∑ i ∈ Finset.range n, c i * (derivY (F := F))^[i] g = translation.coeff p g := by
  intro h
  have h1 := h 1
  rw [sum_iterate_derivY_of_eq_zero (derivY (F := F)).map_one_eq_zero, mul_one,
    HasseSchmidtMap.coeff_one, ite_eq_right hp.out.ne_zero] at h1
  have h2 := h (algebraMap F[X] (RatFunc F) (X ^ p))
  rw [sum_iterate_derivY_of_eq_zero (derivY_X_pow_self p), h1, zero_mul,
    translation_coeff_X_pow_self] at h2
  exact zero_ne_one h2

end RatFuncTranslation

end Singularity
