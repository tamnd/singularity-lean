/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideArtinSchreier

/-!
# The exchange in the dependent defect state

Example 16.6.5 of Volume 10 of the handbook, the state `D^∞`. Let `K` have characteristic `p`, `u ≠ 0` and `s` with `s^p = u^{-1} + us`, `χ ∈ K`, `t = s + χ`, `U = ut`, `σ = us` and `ψ = Y^p - u^p Y - u^{p-1}`. The book computes by hand:

* step 2, `σ^p = u^{p-1} + u^p σ`, so `ψ(σ) = 0`, and for a zero `σ`, `σ + ε` is a zero of `ψ` exactly when `ε^p = u^p ε`;
* step 3, `U - σ = uχ` and `ψ(uX) = u^p (X^p - uX - u^{-1})`;
* step 4, `U^p = u^{p-1} + u^p σ + u^p χ^p`;
* step 5, `U^p - (u^{p-1} + u^p c) = u^p (σ - c) + u^p χ^p`, and `u^{p-1} + u^p c` is the Frobenius barycentre `(-1)^p ψ(c) + c^p`;
* step 7, for `T = U / w` and `ã = u^{p-1} / w^p`, `T^p - ã = (U^p - u^{p-1}) / w^p`; the logarithmic derivative `u ∂/∂u` of `u^{p-1}` is `-u^{p-1}`, and `∂/∂w` kills `w^p`;
* step 8, `l'(u) = l(U)` for `l = k(u, w)` and `l' = k(w, U)`;
* step 9, the exchange polynomial `Φ_u(Y) = U^p - U Y^p - Y^{p-1}` has `Φ_u(u) = ψ(U)` and derivative `Y^{p-2}`, which does not vanish at its zeros when `U ≠ 0`;
* step 12, `ã(Y, w) - T^p = (Y^{p-1} - U^p) / w^p`, and for a root `Y_0` of `Y^{p-1} = U^p`, `Φ_u(Y_0 + Z) = -U Y_0^p + Y_0^{p-2} Z - ∑_{k=2}^{p-1} (-1)^k Y_0^{p-1-k} Z^k - U Z^p`, from `(a + b)^{p-1} = ∑_{k<p} a^{p-1-k} (-b)^k` in characteristic `p`; for `p = 2` the root is `Y_0 = U^2`.

## Main results

* `pow_sigma_defectExample`, `eval_sigma_defectExample` and `eval_add_defectExample`: step 2.
* `sub_sigma_defectExample` and `eval_mul_defectExample`: step 3.
* `pow_defectExample`: step 4.
* `pow_sub_defectExample` and `barycentre_defectExample`: step 5.
* `div_pow_sub_defectExample`, `X_mul_derivative_X_pow_sub_one` and `derivative_X_pow_char`: step 7.
* `adjoinOne_adjoin_defectExample`: step 8.
* `defectExchangePoly`, `eval_defectExchangePoly`, `eval_self_defectExchangePoly`, `derivative_defectExchangePoly` and `eval_derivative_ne_zero_defectExchangePoly`: step 9.
* `pow_sub_div_defectExample`, `add_pow_sub_one_char`, `eval_add_defectExchangePoly` and `eq_sq_defectExample`: step 12.

## Choices

The book takes `k` algebraically closed, `H = k((u^{ℤ[1/p]}))`, `E_0 = k(u, w)` and `s ∈ H` as in Examples 16.1.2 and 16.1.5, and `χ ∈ u^2 𝔽_p[[u]]` transcendental over `E_0`. The identities of steps 2 to 5, 7, 9 and 12 hold in any field `K` of characteristic `p` with `s^p = u^{-1} + us`, and the identity of step 8 holds for any three elements `u, w, U` of `Ω`. The derivatives of step 7 are stated for polynomials over `K`.

## What is not proved

The state `(l, U)` and its distance `δ` of step 1, the zeros of `ψ` and the potential `p` of steps 2 and 3, and the minimal power approximation, the Krasner pair and case W-in of step 4 are in `OneVariable/InsideDefectState.lean`, for `H` and `E_0` as in Example 16.1.2 and with the facts about `s` from Example 16.1.5 as hypotheses. The supremum of step 5 and the count of step 6 are in `OneVariable/InsideDefectCount.lean`. The zeros of `Φ_u` near `u` of step 10 and the bound `pot(l', u, ψ') ≤ 1` of step 11 are in `OneVariable/InsideDefectRoots.lean`. The irreducibility of `ψ` over `l^h`, `rds(l, ψ) = p^2` and `μ(l, U, ψ) = (2p, p^2)` of step 3 are in `OneVariable/InsideDefectIrreducible.lean`, with Example 16.1.5, step 3, as a hypothesis. The values of step 7, `|w| = |U|`, `|ã| = 1`, `σ_1 = |u^{2 - 1/p}|` and `dist(T, E_0) = |u^{1/p}|`, are in `OneVariable/InsideDefectNormalize.lean`. The algebraic independence of `u`, `w` and `U`, the transcendence degree `2` of `l' = k(w, U)` and the state `(l', u)` of step 8 are in `OneVariable/InsideDefectExchanged.lean`. The zeros of `Φ_u` near a root `Y_0` of `Y^{p-1} = U^p` and the exchange point `w_0` of step 12, with the second row of Figure 16.6.1, are in `OneVariable/InsideDefectExchangePoint.lean`; the first row of Figure 16.6.1 is the count of zeros in `OneVariable/InsideDefectRoots.lean`. Step 13 for `p = 2`, `τ_0 ∈ k(U)^h` and `pot(l', u, ψ') = 0`, is in `OneVariable/InsideDefectHenselization.lean`. The exchange direction `u` of step 7 is in `OneVariable/InsideDefectDirection.lean`. The series `χ` is constructed in `OneVariable/InsideDefectChi.lean`, where the steps hold with no hypotheses for the series `s` of Example 16.1.5. Step 13 for `p ≥ 3` is open in the book.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

section Field

variable {K : Type*} [Field K] {p : ℕ} {u s χ U σ ε c w Y₀ y : K}

/-- Example 16.6.5 of Volume 10, step 2: `σ^p = u^{p-1} + u^p σ` for `σ = us` and `s^p = u^{-1} + us`. -/
theorem pow_sigma_defectExample [hp : Fact p.Prime] (hu : u ≠ 0) (hs : s ^ p = u⁻¹ + u * s)
    (hσ : σ = u * s) : σ ^ p = u ^ (p - 1) + u ^ p * σ := by
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hp1 : u ^ p = u ^ (p - 1) * u := pow_eq_pow_sub_one_mul_of_prime u
  rw [hσ, mul_pow]
  linear_combination u ^ p * hs + u⁻¹ * hp1 + u ^ (p - 1) * hinv

/-- Example 16.6.5 of Volume 10, step 2: `σ = us` is a zero of `ψ = Y^p - u^p Y - u^{p-1}`. -/
theorem eval_sigma_defectExample [Fact p.Prime] (hu : u ≠ 0) (hs : s ^ p = u⁻¹ + u * s)
    (hσ : σ = u * s) : σ ^ p - u ^ p * σ - u ^ (p - 1) = 0 := by
  rw [pow_sigma_defectExample hu hs hσ]
  ring

/-- Example 16.6.5 of Volume 10, step 2: if `σ` is a zero of `ψ = Y^p - u^p Y - u^{p-1}`, then `σ + ε` is a zero exactly when `ε^p = u^p ε`. -/
theorem eval_add_defectExample [Fact p.Prime] [CharP K p]
    (hσ : σ ^ p - u ^ p * σ - u ^ (p - 1) = 0) :
    (σ + ε) ^ p - u ^ p * (σ + ε) - u ^ (p - 1) = 0 ↔ ε ^ p = u ^ p * ε := by
  rw [add_pow_char]
  constructor
  · intro h
    linear_combination h - hσ
  · intro h
    linear_combination hσ + h

/-- Example 16.6.5 of Volume 10, step 3: `U - σ = uχ` for `U = u(s + χ)` and `σ = us`. -/
theorem sub_sigma_defectExample (hU : U = u * (s + χ)) (hσ : σ = u * s) : U - σ = u * χ := by
  rw [hU, hσ]
  ring

/-- Example 16.6.5 of Volume 10, step 3: `ψ(uX) = u^p (X^p - uX - u^{-1})` for `ψ = Y^p - u^p Y - u^{p-1}`. -/
theorem eval_mul_defectExample [Fact p.Prime] (hu : u ≠ 0) (x : K) :
    (u * x) ^ p - u ^ p * (u * x) - u ^ (p - 1) = u ^ p * (x ^ p - u * x - u⁻¹) := by
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hp1 : u ^ p = u ^ (p - 1) * u := pow_eq_pow_sub_one_mul_of_prime u
  linear_combination u⁻¹ * hp1 + u ^ (p - 1) * hinv

/-- Example 16.6.5 of Volume 10, step 4: `U^p = u^{p-1} + u^p σ + u^p χ^p` for `U = u(s + χ)` and `σ = us`. -/
theorem pow_defectExample [Fact p.Prime] [CharP K p] (hu : u ≠ 0) (hs : s ^ p = u⁻¹ + u * s)
    (hU : U = u * (s + χ)) (hσ : σ = u * s) : U ^ p = u ^ (p - 1) + u ^ p * σ + u ^ p * χ ^ p := by
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hp1 : u ^ p = u ^ (p - 1) * u := pow_eq_pow_sub_one_mul_of_prime u
  rw [hU, mul_pow, add_pow_char, hσ]
  linear_combination u ^ p * hs + u⁻¹ * hp1 + u ^ (p - 1) * hinv

/-- Example 16.6.5 of Volume 10, step 5: `U^p - (u^{p-1} + u^p c) = u^p (σ - c) + u^p χ^p`. -/
theorem pow_sub_defectExample [Fact p.Prime] [CharP K p] (hu : u ≠ 0) (hs : s ^ p = u⁻¹ + u * s)
    (hU : U = u * (s + χ)) (hσ : σ = u * s) (c : K) :
    U ^ p - (u ^ (p - 1) + u ^ p * c) = u ^ p * (σ - c) + u ^ p * χ ^ p := by
  rw [pow_defectExample hu hs hU hσ]
  ring

/-- Example 16.6.5 of Volume 10, step 5: `u^{p-1} + u^p c` is the Frobenius barycentre `(-1)^p ψ(c) + c^p` of the zeros of `ψ = Y^p - u^p Y - u^{p-1}`. -/
theorem barycentre_defectExample [Fact p.Prime] [CharP K p] (c : K) :
    (-1) ^ p * (c ^ p - u ^ p * c - u ^ (p - 1)) + c ^ p = u ^ (p - 1) + u ^ p * c := by
  rw [neg_one_pow_char K p]
  ring

/-- Example 16.6.5 of Volume 10, step 7: for `T = U / w` and `ã = u^{p-1} / w^p`, `T^p - ã = (U^p - u^{p-1}) / w^p`. -/
theorem div_pow_sub_defectExample (U u w : K) :
    (U / w) ^ p - u ^ (p - 1) / w ^ p = (U ^ p - u ^ (p - 1)) / w ^ p := by
  rw [div_pow, sub_div]

/-- Example 16.6.5 of Volume 10, step 7: in characteristic `p`, the logarithmic derivative `X d/dX` of `X^{p-1}` is `-X^{p-1}`. -/
theorem X_mul_derivative_X_pow_sub_one [hp : Fact p.Prime] [CharP K p] :
    (X : K[X]) * derivative (X ^ (p - 1)) = -X ^ (p - 1) := by
  have h1 : ((p - 1 : ℕ) : K) = -1 := by
    rw [Nat.cast_sub hp.out.one_lt.le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [derivative_X_pow, h1, hn, Nat.add_sub_cancel, map_neg, map_one, pow_succ]
  ring

/-- Example 16.6.5 of Volume 10, step 7: in characteristic `p`, the derivative of `X^p` is `0`. -/
theorem derivative_X_pow_char [CharP K p] : derivative (X ^ p : K[X]) = 0 := by
  rw [derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul]

/-- Example 16.6.5 of Volume 10, step 9: the exchange polynomial `Φ_u(Y) = U^p - U Y^p - Y^{p-1}`. -/
noncomputable def defectExchangePoly (U : K) (p : ℕ) : K[X] :=
  Polynomial.C (U ^ p) - Polynomial.C U * X ^ p - X ^ (p - 1)

/-- Example 16.6.5 of Volume 10, step 9: `Φ_u(y) = U^p - U y^p - y^{p-1}`. -/
theorem eval_defectExchangePoly (y : K) :
    (defectExchangePoly U p).eval y = U ^ p - U * y ^ p - y ^ (p - 1) := by
  simp [defectExchangePoly]

/-- Example 16.6.5 of Volume 10, step 9: `Φ_u(u) = ψ(U)` for `ψ = Y^p - u^p Y - u^{p-1}`. -/
theorem eval_self_defectExchangePoly (u : K) :
    (defectExchangePoly U p).eval u = U ^ p - u ^ p * U - u ^ (p - 1) := by
  rw [eval_defectExchangePoly]
  ring

/-- Example 16.6.5 of Volume 10, step 9: in characteristic `p`, the derivative of `Φ_u` is `Y^{p-2}`. -/
theorem derivative_defectExchangePoly [hp : Fact p.Prime] [CharP K p] (U : K) :
    derivative (defectExchangePoly U p) = X ^ (p - 2) := by
  have h1 : ((p - 1 : ℕ) : K) = -1 := by
    rw [Nat.cast_sub hp.out.one_lt.le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  rw [defectExchangePoly, derivative_sub, derivative_sub, derivative_C, derivative_C_mul,
    derivative_X_pow_char, derivative_X_pow, h1, show p - 1 - 1 = p - 2 by omega, map_neg, map_one]
  ring

/-- Example 16.6.5 of Volume 10, step 9: for `U ≠ 0`, the derivative of `Φ_u` does not vanish at a zero of `Φ_u`, since `Φ_u(0) = U^p ≠ 0`; so the zeros of `Φ_u` are simple. -/
theorem eval_derivative_ne_zero_defectExchangePoly [hp : Fact p.Prime] [CharP K p] (hU : U ≠ 0)
    (hy : (defectExchangePoly U p).eval y = 0) :
    (derivative (defectExchangePoly U p)).eval y ≠ 0 := by
  rw [derivative_defectExchangePoly, eval_pow, eval_X]
  refine pow_ne_zero _ ?_
  rintro rfl
  rw [eval_defectExchangePoly, zero_pow hp.out.ne_zero,
    zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), mul_zero, sub_zero, sub_zero] at hy
  exact pow_ne_zero p hU hy

/-- Example 16.6.5 of Volume 10, step 12: `ã(Y, w) - T^p = (Y^{p-1} - U^p) / w^p` for `ã(Y, w) = Y^{p-1} / w^p` and `T = U / w`. -/
theorem pow_sub_div_defectExample (Y U w : K) :
    Y ^ (p - 1) / w ^ p - (U / w) ^ p = (Y ^ (p - 1) - U ^ p) / w ^ p := by
  rw [div_pow, sub_div]

/-- Example 16.6.5 of Volume 10, step 12: in characteristic `p`, `(a + b)^{p-1} = ∑_{k<p} a^{p-1-k} (-b)^k`, since `binom(p-1, k) ≡ (-1)^k mod p`. -/
theorem add_pow_sub_one_char [hp : Fact p.Prime] [CharP K p] (a b : K) :
    (a + b) ^ (p - 1) = ∑ k ∈ Finset.range p, a ^ (p - 1 - k) * (-b) ^ k := by
  by_cases h : a + b = 0
  · have hb : -b = a := by linear_combination -h
    have hk : ∀ k ∈ Finset.range p, a ^ (p - 1 - k) * a ^ k = a ^ (p - 1) := fun k hk => by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.1 hk))]
    rw [h, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), hb, Finset.sum_congr rfl hk,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · refine mul_right_cancel₀ h ?_
    have hg := geom_sum₂_mul (-b) a p
    rw [Finset.sum_congr rfl fun i _ => mul_comm ((-b) ^ i) (a ^ (p - 1 - i))] at hg
    have hn : (-b) ^ p = -b ^ p := by rw [neg_pow, neg_one_pow_char K p, neg_one_mul]
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, add_pow_char]
    linear_combination hg + hn

/-- Example 16.6.5 of Volume 10, step 12: for a root `Y_0` of `Y^{p-1} = U^p`, `Φ_u(Y_0 + Z) = -U Y_0^p + Y_0^{p-2} Z - ∑_{k=2}^{p-1} (-1)^k Y_0^{p-1-k} Z^k - U Z^p`, the constant terms `U^p` and `-Y_0^{p-1}` cancelling. -/
theorem eval_add_defectExchangePoly [hp : Fact p.Prime] [CharP K p] (hY : Y₀ ^ (p - 1) = U ^ p)
    (Z : K) :
    (defectExchangePoly U p).eval (Y₀ + Z) = -U * Y₀ ^ p + Y₀ ^ (p - 2) * Z -
      ∑ k ∈ Finset.Ico 2 p, (-1) ^ k * Y₀ ^ (p - 1 - k) * Z ^ k - U * Z ^ p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.out.two_le).symm⟩
  have hs : ∀ k ∈ Finset.range n, Y₀ ^ (n + 2 - 1 - (k + 1 + 1)) * (-Z) ^ (k + 1 + 1) =
      (-1) ^ (2 + k) * Y₀ ^ (n + 2 - 1 - (2 + k)) * Z ^ (2 + k) := fun k _ => by
    rw [neg_pow, show k + 1 + 1 = 2 + k by ring]
    ring
  rw [eval_defectExchangePoly, add_pow_char, add_pow_sub_one_char, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Finset.sum_congr rfl hs]
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - (0 + 1) = n by omega, Nat.sub_zero,
    pow_zero, zero_add, pow_one, mul_one] at hY ⊢
  linear_combination (-1 : K) * hY

/-- Example 16.6.5 of Volume 10, step 12: for `p = 2` the root of `Y^{p-1} = U^p` is `Y_0 = U^2`. -/
theorem eq_sq_defectExample (hY : Y₀ ^ (2 - 1) = U ^ 2) : Y₀ = U ^ 2 := by
  simpa using hY

end Field

section Hahn

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Example 16.6.5 of Volume 10, step 8: `l'(u) = l(U)` for `l = k(u, w)` and `l' = k(w, U)`, both being `k(u, w, U)`. -/
theorem adjoinOne_adjoin_defectExample (u w U : HahnSeries ℝ κ) :
    adjoinOne (IntermediateField.adjoin k {w, U}) u =
      adjoinOne (IntermediateField.adjoin k {u, w}) U := by
  have hu : u ∈ adjoinOne (IntermediateField.adjoin k {u, w}) U :=
    le_adjoinOne _ _ (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hw : w ∈ adjoinOne (IntermediateField.adjoin k {u, w}) U :=
    le_adjoinOne _ _ (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
  have hw' : w ∈ adjoinOne (IntermediateField.adjoin k {w, U}) u :=
    le_adjoinOne _ _ (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hU : U ∈ adjoinOne (IntermediateField.adjoin k {w, U}) u :=
    le_adjoinOne _ _ (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
  refine le_antisymm (adjoinOne_le (IntermediateField.adjoin_le_iff.2
    (Set.insert_subset_iff.2 ⟨hw, Set.singleton_subset_iff.2 mem_adjoinOne_self⟩)) hu)
    (adjoinOne_le (IntermediateField.adjoin_le_iff.2
    (Set.insert_subset_iff.2 ⟨mem_adjoinOne_self, Set.singleton_subset_iff.2 hw'⟩)) hU)

end Hahn

end Singularity.Monomialization
