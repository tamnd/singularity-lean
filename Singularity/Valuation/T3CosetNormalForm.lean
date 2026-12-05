/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CriticalCoset
import Singularity.Valuation.T3GaussPoint

/-!
# The normal form of the equation of a step of degree `p`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, chain A, fourth module. It proves Lemma 7.13.24 and Proposition 7.13.25 of Volume 9 of the handbook. In the route C report these are Lemma 1.11 and Proposition 1.13. They come from [Tem3, Lemma 6.2.9] and [Tem3, Proposition 6.2.4].

The fields are subfields of one algebraically closed valued field `Ω` of characteristic `p` with values in `ℝ≥0`. Small values mean near elements. The data (N) of the handbook are a subfield `k` and a split coordinate `z` over `k` at the distance `ρ` (`T3SplitCoordinate.IsSplitAt k z ρ`): `ρ > 0`, `ρ < v (z - c)` for each `c` algebraic over `k`, and the values `v (z - c)` for `c ∈ k` come arbitrarily near `ρ`. The field `K` is the closure of `k(z)`, that is `adjoinClosure k z`. For `a, b ∈ Ω` put `g (T) = T ^ p - a T + b`. Condition (C1) of the handbook is `T3CriticalCoset.IsCriticalCoset p K a b s`.

## Main results

* `Singularity.T3CosetNormalForm.leadingCoeff_mul_pow_le`: Lemma 7.13.24. Let `a ∈ {0, 1}`, with `s = 1` if `a = 1`. Let `B` be a polynomial over `k` of degree `m` with `p ∤ m` and the leading coefficient `b_m`. If the values `v (c ^ p - a c + B (z))` for `c ∈ K` come arbitrarily near `s` from above, then `v (b_m) ρ ^ m ≤ s`, and `v (b_m) ρ ^ m < s` if `m ≥ 2`.
* `Singularity.T3CosetNormalForm.isCriticalCoset_move`: a move `b ↦ b + (c ^ p - a c) + d` with `c ∈ K` and `v d < s` keeps (C1). This is the first paragraph of the proof of Proposition 7.13.25.
* `Singularity.T3CosetNormalForm.exists_normalForm`: Proposition 7.13.25. If `b ∈ K` and (C1) holds, then there are `c ∈ K` and `d` with `v d < s` such that `b + (c ^ p - a c) + d = b₀ + b₁ z` for some `b₀, b₁ ∈ k`. So the new coefficient is in `k` (if `b₁ = 0`) or it generates `K` (if `b₁ ≠ 0`).

## The proof

For Lemma 7.13.24, approximate `c ∈ K` by a polynomial value `C (z)` (Lemma 7.13.19, `T3GaussPoint.isLimit_polynomial`). Then `F = B + C ^ p - a C` has a small value at `z`, so the Gauss bound (Lemma 7.13.17, part 1, `T3GaussPoint.valuation_taylor_coeff_mul_le`) makes each coefficient `F_i` of `F (X + z)` small: `v (F_i) ρ ^ i < s'`.

In the case `a = 0`, the derivative of `C ^ p` is `0`, so `F_1 = B' (z)`. The polynomial `B'` has the degree `m - 1` and the leading coefficient `m b_m`, and `v (m) = 1`. The leading coefficient bound (Lemma 7.13.17, part 2) gives the claim.

In the case `a = 1`, the handbook takes `p ^ n`-th roots. This file uses `p ^ n`-th powers in their place, so it does not use that `k` is perfect. For a sequence `x` put `S x 0 = x 0` and `S x (M + 1) = (S x M) ^ p + x (M + 1)` (`frobSum`). Let `x_n` be the coefficient of `X ^ (p ^ n)` in `F (X + z)`, and let `e_n` be that of `C (X + z)`. In characteristic `p`, `(C ^ p)(X + z)` has the coefficient `e_(n - 1) ^ p` at `X ^ (p ^ n)` for `n ≥ 1`, and `0` at `X`. So `S` of the sequence for `C ^ p - C` telescopes to `-e_M`, which is `0` for large `M`. So `S x M` is `γ ^ (p ^ (M - m))`, where `γ = P (z)` for the polynomial `P` over `k` with `P_0 = B'` and `P_(M + 1) = P_M ^ p + D^(p ^ (M + 1)) B` (`frobPoly`), at `M = m`. The bound on the `x_n` gives `v (γ) ρ ^ (p ^ m) ≤ 1`. The polynomial `P` has the degree `p ^ m (m - 1)` and the leading coefficient `(m b_m) ^ (p ^ m)`, so the leading coefficient bound gives `v (b_m) ^ (p ^ m) ρ ^ (p ^ m (m - 1)) ≤ v (γ)`, with strict inequality if `m ≥ 2`. Together, `(v (b_m) ρ ^ m) ^ (p ^ m) ≤ 1`.

For Proposition 7.13.25, approximate `b` by `B (z)` with `B` over `k`, and lower the degree `m` of `B` while `m ≥ 2`. If `p ∣ m`, the move by `c = e z ^ (m / p)` with `e ^ p = -b_m` removes the leading term. Here `k` is perfect. If `p ∤ m`, Lemma 7.13.24 gives `v (b_m) ρ ^ m < s`, so some `z₀ ∈ k` has `v (b_m) v (z - z₀) ^ m < s`, and the move by `d = -b_m (z - z₀) ^ m` removes the leading term.

## The scope

* The move of Proposition 7.13.25 keeps (C1) by `isCriticalCoset_move`, and `g (x + c) + d` is `x ^ p - a x + b + (c ^ p - a c) + d` in characteristic `p`. So condition (C2) for `α` becomes condition (C2) for `α - c`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: Lemma 7.13.17, Lemma 7.13.19, Lemma 7.13.24 and Proposition 7.13.25.
* The route C report, Part 1: Lemma 1.11 and Proposition 1.13.
* [Tem3] M. Temkin, Tame distillation and desingularization by p-alterations, Ann. of Math. 186 (2017), arXiv:1508.06255, Lemma 6.2.9 and Proposition 6.2.4.
-/

open scoped NNReal Polynomial Topology

open Polynomial Filter

namespace Singularity

namespace T3CosetNormalForm

open T3QuotedInputs T3SplitCoordinate T3PDegreeAtMostM T3CriticalCoset

/-! ### Frobenius sums -/

section FrobSum

variable {Ω : Type*} [Field Ω] (p : ℕ)

/-- **The Frobenius sum** (Volume 9, Step 1 of the case `a = 1` of the proof of Lemma 7.13.24 of the handbook, with `p ^ n`-th powers in place of `p ^ n`-th roots). For a sequence `x` put `S x 0 = x 0` and `S x (M + 1) = (S x M) ^ p + x (M + 1)`. So `S x M` is the sum of the terms `x n ^ (p ^ (M - n))` for `n ≤ M`. -/
def frobSum (x : ℕ → Ω) : ℕ → Ω
  | 0 => x 0
  | M + 1 => frobSum x M ^ p + x (M + 1)

variable [hp : Fact p.Prime] [CharP Ω p]

/-- **The Frobenius sum is additive.** In characteristic `p`, the map `y ↦ y ^ p` is additive. -/
theorem frobSum_add (x y : ℕ → Ω) (M : ℕ) :
    frobSum p (fun n => x n + y n) M = frobSum p x M + frobSum p y M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [frobSum]
    rw [ih, add_pow_char]
    ring

/-- **A telescoping Frobenius sum.** If `x 0 = -e 0` and `x (n + 1) = e n ^ p - e (n + 1)`, then `S x M = -e M`. -/
theorem frobSum_telescope (e x : ℕ → Ω) (h0 : x 0 = -e 0)
    (hs : ∀ n, x (n + 1) = e n ^ p - e (n + 1)) (M : ℕ) : frobSum p x M = -e M := by
  induction M with
  | zero => exact h0
  | succ M ih =>
    have hneg : (-e M) ^ p = -e M ^ p := by
      simpa [frobenius_def] using map_neg (frobenius Ω p) (e M)
    rw [frobSum, ih, hs, hneg]
    ring

omit hp [CharP Ω p] in
/-- **A Frobenius sum with no new terms.** If `x n = 0` for each `n > N`, then `S x (N + d) = (S x N) ^ (p ^ d)`. -/
theorem frobSum_eq_pow (x : ℕ → Ω) {N : ℕ} (hx : ∀ n, N < n → x n = 0) (d : ℕ) :
    frobSum p x (N + d) = frobSum p x N ^ p ^ d := by
  induction d with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ d ih =>
    rw [← add_assoc, frobSum, ih, hx (N + d + 1) (by omega), add_zero, ← pow_mul, ← pow_succ]

variable [Valued Ω ℝ≥0]

omit [CharP Ω p] in
/-- **The bound on a Frobenius sum** (Volume 9, Step 2 of the case `a = 1` of the proof of Lemma 7.13.24 of the handbook). Let `1 ≤ s` and `v (x n) ρ ^ (p ^ n) < s` for each `n`. Then `v (S x M) ρ ^ (p ^ M) < s ^ (p ^ M)`. -/
theorem valuation_frobSum_mul_lt {x : ℕ → Ω} {ρ s : ℝ≥0} (hs : 1 ≤ s)
    (hx : ∀ n, Valued.v (x n) * ρ ^ p ^ n < s) (M : ℕ) :
    Valued.v (frobSum p x M) * ρ ^ p ^ M < s ^ p ^ M := by
  induction M with
  | zero => simpa [frobSum] using hx 0
  | succ M ih =>
    have h1 : Valued.v (frobSum p x M ^ p) * ρ ^ p ^ (M + 1) < s ^ p ^ (M + 1) := by
      rw [map_pow, pow_succ, pow_mul, pow_mul, ← mul_pow]
      exact pow_lt_pow_left₀ ih zero_le hp.out.ne_zero
    have h2 : Valued.v (x (M + 1)) * ρ ^ p ^ (M + 1) < s ^ p ^ (M + 1) :=
      (hx (M + 1)).trans_le (le_self_pow₀ hs (pow_ne_zero _ hp.out.ne_zero))
    rw [frobSum]
    refine (mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le).trans_lt ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    exact max_lt h1 h2

end FrobSum

/-! ### The coefficients at the powers of `p` -/

section Coeff

variable {Ω : Type*} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

/-- **The coefficients of a `p`-th power.** In characteristic `p`, `Q ^ p` has the coefficient `(Q_n) ^ p` at `X ^ (p n)`. -/
theorem coeff_pow_char_mul (Q : Polynomial Ω) (n : ℕ) : (Q ^ p).coeff (p * n) = Q.coeff n ^ p := by
  rw [← map_frobenius_expand p Q, coeff_map, coeff_expand hp.out.pos]
  simp [Nat.mul_div_cancel_left n hp.out.pos, frobenius_def]

/-- **A `p`-th power has no linear term.** -/
theorem coeff_pow_char_one (Q : Polynomial Ω) : (Q ^ p).coeff 1 = 0 := by
  rw [← map_frobenius_expand p Q, coeff_map, coeff_expand hp.out.pos]
  simp [hp.out.ne_one]

omit hp [CharP Ω p] in
/-- **The coefficients at the powers of `p`.** The coefficient of `X ^ (p ^ n)` in `G (X + z)`. -/
noncomputable def tcoeff (z : Ω) (G : Polynomial Ω) (n : ℕ) : Ω :=
  (taylor z G).coeff (p ^ n)

/-- **The Artin-Schreier telescope** (Volume 9, Step 1 of the case `a = 1` of the proof of Lemma 7.13.24 of the handbook). For `F = G + H ^ p - H`, the Frobenius sum of the coefficients of `F (X + z)` at the powers of `p` is that of `G` minus the coefficient of `H (X + z)` at `X ^ (p ^ M)`. -/
theorem frobSum_tcoeff_add_pow_sub (z : Ω) (G H : Polynomial Ω) (M : ℕ) :
    frobSum p (tcoeff p z (G + H ^ p - H)) M =
      frobSum p (tcoeff p z G) M - (taylor z H).coeff (p ^ M) := by
  have h : tcoeff p z (G + H ^ p - H) =
      fun n => tcoeff p z G n + (tcoeff p z (H ^ p) n - tcoeff p z H n) := by
    funext n
    simp only [tcoeff, map_sub, map_add, coeff_add, coeff_sub]
    ring
  rw [h, frobSum_add, frobSum_telescope p (fun n => (taylor z H).coeff (p ^ n))
    (fun n => tcoeff p z (H ^ p) n - tcoeff p z H n)]
  · ring
  · simp only [tcoeff, pow_zero, taylor_pow, coeff_pow_char_one, zero_sub]
  · intro n
    simp only [tcoeff, taylor_pow]
    rw [pow_succ' p n, coeff_pow_char_mul p]

end Coeff

/-! ### The polynomial of the Frobenius sum -/

section FrobPoly

variable {Ω : Type*} [Field Ω] (p : ℕ) {k : Subfield Ω}

/-- **The polynomial of the Frobenius sum.** For a polynomial `B` over `k` put `P_0 = D^(1) B = B'` and `P_(M + 1) = P_M ^ p + D^(p ^ (M + 1)) B`, with the Hasse derivatives `D^(i)`. Its value at `z` is the Frobenius sum of the coefficients of `B (X + z)` at the powers of `p` (`aeval_frobPoly`). -/
noncomputable def frobPoly (B : k[X]) : ℕ → k[X]
  | 0 => hasseDeriv 1 B
  | M + 1 => frobPoly B M ^ p + hasseDeriv (p ^ (M + 1)) B

/-- **The value of `frobPoly`.** -/
theorem aeval_frobPoly (z : Ω) (B : k[X]) (M : ℕ) :
    aeval z (frobPoly p B M) = frobSum p (tcoeff p z (B.map (algebraMap k Ω))) M := by
  have h : ∀ n, aeval z (hasseDeriv (p ^ n) B) = tcoeff p z (B.map (algebraMap k Ω)) n := fun n => by
    rw [tcoeff, taylor_coeff, hasseDeriv_map, eval_map_algebraMap]
  induction M with
  | zero => simpa [frobPoly, frobSum] using h 0
  | succ M ih => rw [frobPoly, frobSum, map_add, map_pow, ih, h]

variable [hp : Fact p.Prime] [CharP Ω p]

/-- **The degree and the leading coefficient of `frobPoly`** (Volume 9, Step 3 of the case `a = 1` of the proof of Lemma 7.13.24 of the handbook). Let `B` have the degree `m` with `p ∤ m` and the leading coefficient `b_m`. Then `P_M` has the degree `p ^ M (m - 1)` and the leading coefficient `(b_m m) ^ (p ^ M)`. The term `(B') ^ (p ^ M)` is the leading one, because `D^(p ^ n) B` has the degree at most `m - p ^ n`. -/
theorem natDegree_frobPoly (B : k[X]) (hm : ¬ p ∣ B.natDegree) (M : ℕ) :
    (frobPoly p B M).natDegree = p ^ M * (B.natDegree - 1) ∧
      (frobPoly p B M).leadingCoeff = (B.leadingCoeff * B.natDegree) ^ p ^ M := by
  have : CharP k p := Subfield.charP k p
  obtain ⟨m', hm'⟩ : ∃ m', B.natDegree = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h] at hm
    exact hm (dvd_zero p)
  have hB0 : B ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hm'
    omega
  have hmk : (B.natDegree : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact hm
  have hlc : B.leadingCoeff * B.natDegree ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.2 hB0) hmk
  have hm1 : B.natDegree - 1 = m' := by omega
  rw [hm1]
  induction M with
  | zero =>
    rw [frobPoly, hasseDeriv_one', pow_zero, one_mul, pow_one]
    have hcoeff : (derivative B).coeff m' = B.leadingCoeff * B.natDegree := by
      rw [coeff_derivative, leadingCoeff, hm']
      push_cast
      ring
    have hdeg : (derivative B).natDegree = m' :=
      natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_derivative_le B).trans (by omega))
        (by rw [hcoeff]; exact hlc)
    refine ⟨hdeg, ?_⟩
    show (derivative B).coeff (derivative B).natDegree = _
    rw [hdeg, hcoeff]
  | succ M ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpow1 : (frobPoly p B M ^ p).natDegree = p ^ (M + 1) * m' := by
      rw [natDegree_pow, ih1, pow_succ]
      ring
    have hpow2 : (frobPoly p B M ^ p).leadingCoeff = (B.leadingCoeff * B.natDegree) ^ p ^ (M + 1) := by
      rw [leadingCoeff_pow, ih2, ← pow_mul, ← pow_succ]
    rw [frobPoly]
    by_cases hD : hasseDeriv (p ^ (M + 1)) B = 0
    · rw [hD, add_zero]
      exact ⟨hpow1, hpow2⟩
    have hle : p ^ (M + 1) ≤ m' + 1 := by
      by_contra h
      exact hD (hasseDeriv_eq_zero_of_lt_natDegree B _ (by omega))
    have hq : 2 ≤ p ^ (M + 1) := hp.out.two_le.trans (le_self_pow hp.out.one_lt.le (Nat.succ_ne_zero M))
    have hDdeg := natDegree_hasseDeriv_le B (p ^ (M + 1))
    rw [hm'] at hDdeg
    have hmq : m' ≤ p ^ (M + 1) * m' := Nat.le_mul_of_pos_left m' (by omega)
    have hlt : (hasseDeriv (p ^ (M + 1)) B).natDegree < (frobPoly p B M ^ p).natDegree := by
      rw [hpow1]
      omega
    refine ⟨by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpow1], ?_⟩
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt), hpow2]

end FrobPoly

/-! ### Lemma 7.13.24 -/

section Leading

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} {z : Ω} {ρ : ℝ≥0}

omit hp [CharP Ω p] in
/-- **A polynomial value near an element of `K`** (Volume 9, Lemma 7.13.19 of the handbook). Each element `c` of the closure of `k(z)` has polynomials `C` over `k` with `v (C (z) - c)` as small as we want. -/
theorem exists_aeval_near (hz : IsSplitAt k z ρ) {c : Ω} (hc : c ∈ adjoinClosure k z) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ C : k[X], Valued.v (aeval z C - c) < ε := by
  have h := T3GaussPoint.isLimit_polynomial hz (T3BaseChangeHR.isLimit_iff_mem_closure.2 hc)
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, mem_closure_iff_valuation] at h
  obtain ⟨_, ⟨C, rfl⟩, hC⟩ := h ε hε
  exact ⟨C, by rw [Valuation.map_sub_swap]; exact hC⟩

omit [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CharP Ω p] in
/-- **A small term `δ ^ p - a δ`.** If `a ∈ {0, 1}`, `v δ ≤ 1` and `v δ < s`, then `v (δ ^ p - a δ) < s`. -/
theorem valuation_pow_sub_mul_lt {a δ : Ω} (ha : a = 0 ∨ a = 1) {s : ℝ≥0} (hδ1 : Valued.v δ ≤ 1)
    (hδ : Valued.v δ < s) : Valued.v (δ ^ p - a * δ) < s := by
  have h1 : Valued.v (δ ^ p) < s := by
    rw [map_pow]
    exact (pow_le_of_le_one zero_le hδ1 hp.out.ne_zero).trans_lt hδ
  rcases ha with rfl | rfl
  · simpa using h1
  · rw [one_mul]
    exact Valuation.map_sub_lt _ h1 hδ

/-- **The polynomial `F`** (Volume 9, Step 0 of the proof of Lemma 7.13.24 of the handbook). Let `a = a'` with `a ∈ {0, 1}` and `a' ∈ k`, and let `c ∈ K` with `v (c ^ p - a c + B (z)) < s'`. Then some polynomial `C` over `k` has `v (F (z)) < s'` for `F = B + C ^ p - a' C`. -/
theorem exists_poly_lt (hz : IsSplitAt k z ρ) {a : Ω} (ha : a = 0 ∨ a = 1) {a' : k}
    (ha' : (a' : Ω) = a) {B : k[X]} {s' : ℝ≥0} (hs' : 0 < s') {c : Ω}
    (hc : c ∈ adjoinClosure k z) (hcs : Valued.v (c ^ p - a * c + aeval z B) < s') :
    ∃ C : k[X], Valued.v (aeval z (B + C ^ p - Polynomial.C a' * C)) < s' := by
  obtain ⟨C, hC⟩ := exists_aeval_near hz hc (lt_min one_pos hs')
  refine ⟨C, ?_⟩
  set δ := aeval z C - c with hδ
  have he : aeval z (B + C ^ p - Polynomial.C a' * C) =
      (c ^ p - a * c + aeval z B) + (δ ^ p - a * δ) := by
    have hCz : aeval z C = c + δ := by rw [hδ]; ring
    rw [map_sub, map_add, map_mul, map_pow, aeval_C, hCz, add_pow_char]
    change aeval z B + (c ^ p + δ ^ p) - (a' : Ω) * (c + δ) = _
    rw [ha']
    ring
  rw [he]
  exact Valuation.map_add_lt _ hcs
    (valuation_pow_sub_mul_lt p ha (hC.le.trans (min_le_left _ _)) (hC.trans_le (min_le_right _ _)))

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The leading coefficient of `P_M`** (Volume 9, Lemma 7.13.17, part 2, of the handbook, for the polynomial `frobPoly`). Let `B` have the degree `m` with `p ∤ m` and the leading coefficient `b_m`. Then `v (b_m) ^ (p ^ M) ρ ^ (p ^ M (m - 1)) ≤ v (P_M (z))`, with strict inequality if `m ≥ 2`. -/
theorem valuation_leadingCoeff_frobPoly (hz : IsSplitAt k z ρ) {B : k[X]} (hm : ¬ p ∣ B.natDegree)
    (M : ℕ) :
    Valued.v (B.leadingCoeff : Ω) ^ p ^ M * ρ ^ (p ^ M * (B.natDegree - 1)) ≤
        Valued.v (aeval z (frobPoly p B M)) ∧
      (2 ≤ B.natDegree → Valued.v (B.leadingCoeff : Ω) ^ p ^ M * ρ ^ (p ^ M * (B.natDegree - 1)) <
        Valued.v (aeval z (frobPoly p B M))) := by
  obtain ⟨hdeg, hlc⟩ := natDegree_frobPoly p B hm M
  have hv : Valued.v ((frobPoly p B M).leadingCoeff : Ω) = Valued.v (B.leadingCoeff : Ω) ^ p ^ M := by
    rw [hlc]
    push_cast
    rw [map_pow, map_mul, T3TameClosedField.valuation_natCast_eq_one p hm, mul_one]
  have h1 := T3GaussPoint.leadingCoeff_mul_pow_le_valuation_aeval (fun c hc => (hz.far c hc).le)
    (frobPoly p B M)
  rw [hv, hdeg] at h1
  refine ⟨h1, fun h2 => ?_⟩
  have hne : (frobPoly p B M).natDegree ≠ 0 := by
    rw [hdeg]
    exact mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (by omega)
  have h3 := T3GaussPoint.leadingCoeff_mul_pow_lt_valuation_aeval hz.far (frobPoly p B M) hne
  rwa [hv, hdeg] at h3

/-- **Lemma 7.13.24, the case `a = 0`** (Volume 9 of the handbook). If the values `v (c ^ p + B (z))` for `c ∈ K` come arbitrarily near `s` from above, then `v (B' (z)) ρ ≤ s`. The derivative of `C ^ p` is `0`, so the coefficient of `X` in `F (X + z)` is `B' (z)`. -/
theorem valuation_aeval_derivative_mul_le (hz : IsSplitAt k z ρ) {B : k[X]} {s : ℝ≥0}
    (hinf : ∀ s' : ℝ≥0, s < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - 0 * c + aeval z B) < s') :
    Valued.v (aeval z (derivative B)) * ρ ≤ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hcs⟩ := hinf _ hlt
  obtain ⟨C, hC⟩ := exists_poly_lt p hz (Or.inl rfl) (a' := 0) (by simp)
    (lt_of_le_of_lt zero_le hlt) hc hcs
  rw [map_zero, zero_mul, sub_zero] at hC
  have h := T3GaussPoint.valuation_hasseDeriv_mul_le (fun c hc => (hz.far c hc).le) (B + C ^ p) 1
  rw [hasseDeriv_one', pow_one, Polynomial.map_add, Polynomial.map_pow, derivative_add,
    derivative_pow, CharP.cast_eq_zero Ω p, C_0, zero_mul, zero_mul, add_zero, derivative_map,
    eval_map_algebraMap] at h
  exact absurd (h.trans_lt hC) (lt_irrefl _)

/-- **Lemma 7.13.24, Step 2 of the case `a = 1`** (Volume 9 of the handbook). If the values `v (c ^ p - c + B (z))` for `c ∈ K` come arbitrarily near `1` from above, then `v (P_m (z)) ρ ^ (p ^ m) ≤ 1` for the polynomial `P_m = frobPoly p B m` with `m = deg B`. -/
theorem valuation_aeval_frobPoly_mul_le (hz : IsSplitAt k z ρ) {B : k[X]}
    (hinf : ∀ s' : ℝ≥0, 1 < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - 1 * c + aeval z B) < s') :
    Valued.v (aeval z (frobPoly p B B.natDegree)) * ρ ^ p ^ B.natDegree ≤ 1 := by
  set m := B.natDegree
  set γ := aeval z (frobPoly p B m) with hγ
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ≥0), t ^ p ^ m < Valued.v γ * ρ ^ p ^ m :=
    (continuous_pow (p ^ m)).continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
  obtain ⟨s', hs'1, hs'⟩ := exists_gt_of_eventually hev
  obtain ⟨c, hc, hcs⟩ := hinf s' hs'1
  obtain ⟨C, hC⟩ := exists_poly_lt p hz (Or.inr rfl) (a' := 1) (by simp)
    (zero_lt_one.trans hs'1) hc hcs
  rw [map_one, one_mul] at hC
  set d := C.natDegree
  have hx : ∀ n, Valued.v (tcoeff p z ((B + C ^ p - C).map (algebraMap k Ω)) n) * ρ ^ p ^ n < s' :=
    fun n => (T3GaussPoint.valuation_taylor_coeff_mul_le (fun c hc => (hz.far c hc).le)
      (B + C ^ p - C) (p ^ n)).trans_lt hC
  have h1 := valuation_frobSum_mul_lt p hs'1.le hx (m + d)
  have hB0 : ∀ n, m < n → tcoeff p z (B.map (algebraMap k Ω)) n = 0 := fun n hn => by
    rw [tcoeff]
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_taylor, natDegree_map]
    exact hn.trans (Nat.lt_pow_self hp.out.one_lt)
  have hC0 : (taylor z (C.map (algebraMap k Ω))).coeff (p ^ (m + d)) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_taylor, natDegree_map]
    have := Nat.lt_pow_self hp.out.one_lt (n := m + d)
    omega
  have h2 : frobSum p (tcoeff p z ((B + C ^ p - C).map (algebraMap k Ω))) (m + d) = γ ^ p ^ d := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, frobSum_tcoeff_add_pow_sub,
      hC0, sub_zero, frobSum_eq_pow p _ hB0, hγ, aeval_frobPoly]
  rw [h2, map_pow, pow_add, pow_mul, pow_mul, ← mul_pow] at h1
  exact absurd (lt_of_pow_lt_pow_left₀ _ zero_le h1) (not_lt.2 hs'.le)

/-- **Lemma 7.13.24, the case `a = 1`** (Volume 9 of the handbook, Steps 1 to 3 of the case `a = 1`). Let `B` have the degree `m` with `p ∤ m` and the leading coefficient `b_m`. If the values `v (c ^ p - c + B (z))` for `c ∈ K` come arbitrarily near `1` from above, then `v (b_m) ρ ^ m ≤ 1`, and `v (b_m) ρ ^ m < 1` if `m ≥ 2`. -/
theorem leadingCoeff_mul_pow_le_one (hz : IsSplitAt k z ρ) {B : k[X]} (hm : ¬ p ∣ B.natDegree)
    (hinf : ∀ s' : ℝ≥0, 1 < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - 1 * c + aeval z B) < s') :
    Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree ≤ 1 ∧
      (2 ≤ B.natDegree → Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree < 1) := by
  obtain ⟨m', hm'⟩ : ∃ m', B.natDegree = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h] at hm
    exact hm (dvd_zero p)
  have h2 := valuation_aeval_frobPoly_mul_le p hz hinf
  obtain ⟨h3, h4⟩ := valuation_leadingCoeff_frobPoly p hz hm B.natDegree
  set q := p ^ B.natDegree with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have he : (Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree) ^ q =
      Valued.v (B.leadingCoeff : Ω) ^ q * ρ ^ (q * (B.natDegree - 1)) * ρ ^ q := by
    rw [hm', Nat.add_sub_cancel]
    ring
  refine ⟨?_, fun hm2 => ?_⟩
  · rw [← pow_le_one_iff_of_nonneg zero_le hq0, he]
    exact (mul_le_mul_of_nonneg_right h3 zero_le).trans h2
  · rw [← pow_lt_one_iff_of_nonneg zero_le hq0, he]
    exact (mul_lt_mul_of_pos_right (h4 hm2) (pow_pos hz.pos _)).trans_le h2

/-- **The leading coefficient** (Volume 9, Lemma 7.13.24 of the handbook, which is [Tem3, Lemma 6.2.9], and Lemma 1.11 of the route C report). Let `z` be a split coordinate over `k` at the distance `ρ`, and let `K` be the closure of `k(z)`. Let `a ∈ {0, 1}` and `s`, with `s = 1` if `a = 1`. Let `B` be a polynomial over `k` of degree `m` with `p ∤ m` and the leading coefficient `b_m`. If the values `v (c ^ p - a c + B (z))` for `c ∈ K` come arbitrarily near `s` from above, then `v (b_m) ρ ^ m ≤ s`, and `v (b_m) ρ ^ m < s` if `m ≥ 2`. In additive notation, `ν (b_m) + m ρ ≥ σ`, strict if `m ≥ 2`. The field `k` need not be perfect. -/
theorem leadingCoeff_mul_pow_le (hz : IsSplitAt k z ρ) {a : Ω} (ha : a = 0 ∨ a = 1) {s : ℝ≥0}
    (hs1 : a = 1 → s = 1) {B : k[X]} (hm : ¬ p ∣ B.natDegree)
    (hinf : ∀ s' : ℝ≥0, s < s' →
      ∃ c ∈ adjoinClosure k z, Valued.v (c ^ p - a * c + aeval z B) < s') :
    Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree ≤ s ∧
      (2 ≤ B.natDegree → Valued.v (B.leadingCoeff : Ω) * ρ ^ B.natDegree < s) := by
  rcases ha with rfl | rfl
  · obtain ⟨h3, h4⟩ := valuation_leadingCoeff_frobPoly p hz hm 0
    have h2 := valuation_aeval_derivative_mul_le p hz hinf
    rw [frobPoly, hasseDeriv_one', pow_zero, pow_one, one_mul] at h3 h4
    obtain ⟨m', hm'⟩ : ∃ m', B.natDegree = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      rw [h] at hm
      exact hm (dvd_zero p)
    rw [hm', Nat.add_sub_cancel] at h3 h4
    rw [hm', pow_succ, ← mul_assoc]
    refine ⟨(mul_le_mul_of_nonneg_right h3 zero_le).trans h2, fun hm2 => ?_⟩
    exact (mul_lt_mul_of_pos_right (h4 hm2) hz.pos).trans_le h2
  · rw [hs1 rfl] at hinf ⊢
    exact leadingCoeff_mul_pow_le_one p hz hm hinf

end Leading

/-! ### Proposition 7.13.25 -/

section NormalForm

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

/-- **A move keeps (C1)** (Volume 9, the first paragraph of the proof of Proposition 7.13.25 of the handbook). Let `g (T) = T ^ p - a T + b` satisfy (C1) over `K`, let `c ∈ K` and `v d < s`. Then `T ^ p - a T + b'` with `b' = b + (c ^ p - a c) + d` satisfies (C1). In characteristic `p`, its value at `x` is `g (x + c) + d`. -/
theorem isCriticalCoset_move {K : Subfield Ω} {a b c d : Ω} {s : ℝ≥0}
    (hcos : IsCriticalCoset p K a b s) (hc : c ∈ K) (hd : Valued.v d < s) :
    IsCriticalCoset p K a (b + (c ^ p - a * c) + d) s := by
  have he : ∀ x : Ω, x ^ p - a * x + (b + (c ^ p - a * c) + d) =
      ((x + c) ^ p - a * (x + c) + b) + d := fun x => by
    rw [add_pow_char]
    ring
  refine ⟨fun x hx => ?_, fun s' hs' => ?_⟩
  · have h1 := hcos.1 (x + c) (add_mem hx hc)
    rw [he, Valuation.map_add_eq_of_lt_left _ (hd.trans h1)]
    exact h1
  · obtain ⟨y, hy, hys⟩ := hcos.2 s' hs'
    refine ⟨y - c, sub_mem hy hc, ?_⟩
    rw [he, sub_add_cancel, Valuation.map_add_eq_of_lt_left _ (hd.trans (hcos.1 y hy))]
    exact hys

omit [Valued Ω ℝ≥0] in
/-- **The equation after a move** (Volume 9, Proposition 7.13.25 of the handbook, the last claim). For `b' = b + (c ^ p - a c) + d`, the value `x ^ p - a x + b'` is `g (x + c) + d` with `g (T) = T ^ p - a T + b`. -/
theorem pow_sub_mul_add_move (a b c d x : Ω) :
    x ^ p - a * x + (b + (c ^ p - a * c) + d) = ((x + c) ^ p - a * (x + c) + b) + d := by
  rw [add_pow_char]
  ring

variable [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {k : Subfield Ω} {z : Ω}
  {ρ : ℝ≥0}

/-- **The normal form for a polynomial value** (Volume 9, the induction in the proof of Proposition 7.13.25 of the handbook). Let `k` be perfect, let `B` be a polynomial over `k`, and let `g (T) = T ^ p - a T + B (z)` satisfy (C1) over `K`. Then there are `c ∈ K` and `d` with `v d < s` such that `B (z) + (c ^ p - a c) + d = b₀ + b₁ z` for some `b₀, b₁ ∈ k`. -/
theorem exists_move_poly (hz : IsSplitAt k z ρ) (hkp : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {a : Ω}
    (ha : a = 0 ∨ a = 1) {s : ℝ≥0} (hs0 : 0 < s) (hs1 : a = 1 → s = 1) (B : k[X])
    (hcos : IsCriticalCoset p (adjoinClosure k z) a (aeval z B) s) :
    ∃ c ∈ adjoinClosure k z, ∃ d : Ω, Valued.v d < s ∧
      ∃ b₀ ∈ k, ∃ b₁ ∈ k, aeval z B + (c ^ p - a * c) + d = b₀ + b₁ * z := by
  obtain ⟨a', ha'⟩ : ∃ a' : k, (a' : Ω) = a := by
    rcases ha with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hal : ∀ x : k, algebraMap k Ω x = x := fun _ => rfl
  have hzK : z ∈ adjoinClosure k z := mem_adjoinClosure k z
  have hkK : k ≤ adjoinClosure k z := le_adjoinClosure k z
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨N, hN⟩ : ∃ N, B.natDegree = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing B with
  | _ m ih =>
    by_cases h1 : m ≤ 1
    · refine ⟨0, zero_mem _, 0, by rwa [map_zero], B.coeff 0, (B.coeff 0).2, B.coeff 1,
        (B.coeff 1).2, ?_⟩
      have hB1 : B.natDegree ≤ 1 := by omega
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hB1]
      simp only [map_add, map_mul, aeval_C, aeval_X, hal, zero_pow hp0, mul_zero, sub_zero,
        add_zero]
      ring
    push Not at h1
    have hB0 : B ≠ 0 := fun h => by
      rw [h, natDegree_zero] at hN
      omega
    have hlc : (B.leadingCoeff : Ω) ∈ k := (B.leadingCoeff).2
    by_cases hdvd : p ∣ m
    · -- The case `p ∣ m`: a move by `c = e z ^ (m / p)` with `e ^ p = -b_m`.
      obtain ⟨e, he, hep⟩ := hkp _ (neg_mem hlc)
      set Q : k[X] := Polynomial.C ⟨e, he⟩ * X ^ (m / p) with hQ
      set B₁ : k[X] := B + Q ^ p - Polynomial.C a' * Q with hB₁
      have hc : e * z ^ (m / p) ∈ adjoinClosure k z := mul_mem (hkK he) (pow_mem hzK _)
      have hQz : aeval z Q = e * z ^ (m / p) := by
        rw [hQ, map_mul, map_pow, aeval_C, aeval_X, hal]
      have hB₁z : aeval z B₁ = aeval z B + ((e * z ^ (m / p)) ^ p - a * (e * z ^ (m / p))) := by
        rw [hB₁, map_sub, map_add, map_mul, map_pow, aeval_C, hQz, hal, ha']
        ring
      have hQp : Q ^ p = -Polynomial.C B.leadingCoeff * X ^ m := by
        have hek : (⟨e, he⟩ : k) ^ p = -B.leadingCoeff := Subtype.ext (by simpa using hep)
        rw [hQ, mul_pow, ← C_pow, hek, ← pow_mul, Nat.div_mul_cancel hdvd, C_neg]
      have hlead : B + Q ^ p = B.eraseLead := by
        have h := eraseLead_add_monomial_natDegree_leadingCoeff B
        rw [hN, ← C_mul_X_pow_eq_monomial] at h
        rw [hQp]
        linear_combination (-1 : k[X]) * h
      have hdeg : B₁.natDegree < m := by
        have h2 : (B + Q ^ p).natDegree < m := by
          rw [hlead]
          exact (eraseLead_natDegree_le B).trans_lt (by omega)
        have h3 : (Polynomial.C a' * Q).natDegree < m := by
          rw [hQ, ← mul_assoc, ← C_mul]
          exact (natDegree_C_mul_X_pow_le _ _).trans_lt (Nat.div_lt_self (by omega) hp.out.one_lt)
        rw [hB₁]
        exact (natDegree_sub_le _ _).trans_lt (max_lt h2 h3)
      have hcos₁ := isCriticalCoset_move p hcos hc (d := 0) (by rwa [map_zero])
      rw [add_zero, ← hB₁z] at hcos₁
      obtain ⟨c₁, hc₁, d₁, hd₁, b₀, hb₀, b₁, hb₁, heq⟩ := ih _ hdeg B₁ hcos₁ rfl
      refine ⟨e * z ^ (m / p) + c₁, add_mem hc hc₁, d₁, hd₁, b₀, hb₀, b₁, hb₁, ?_⟩
      rw [← heq, hB₁z, add_pow_char]
      ring
    · -- The case `p ∤ m`: a move by `d = -b_m (z - z₀) ^ m`.
      have hlt := (leadingCoeff_mul_pow_le p hz ha hs1 (by rwa [hN]) hcos.2).2 (by omega)
      rw [hN] at hlt
      have hev : ∀ᶠ t in 𝓝 ρ, Valued.v (B.leadingCoeff : Ω) * t ^ m < s :=
        (continuousAt_const.mul (continuous_pow m).continuousAt).eventually_lt continuousAt_const hlt
      obtain ⟨ε, hρε, hε⟩ := exists_gt_of_eventually hev
      obtain ⟨z₀, hz₀, hzz₀⟩ := hz.near ε hρε
      set d : Ω := -(B.leadingCoeff : Ω) * (z - z₀) ^ m with hd
      have hdv : Valued.v d < s := by
        rw [hd, map_mul, Valuation.map_neg, map_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hzz₀.le m) zero_le).trans_lt hε
      set B₁ : k[X] := B - Polynomial.C B.leadingCoeff * (X - Polynomial.C ⟨z₀, hz₀⟩) ^ m with hB₁
      have hB₁z : aeval z B₁ = aeval z B + d := by
        simp only [hB₁, hd, map_sub, map_mul, map_pow, aeval_C, aeval_X, hal]
        ring
      have hdeg : B₁.natDegree < m := by
        have hmon : ((X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m).Monic := (monic_X_sub_C _).pow m
        have hlc0 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
        have hd1 : (Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m).natDegree
            = m := by
          rw [natDegree_C_mul hlc0, natDegree_pow, natDegree_X_sub_C, mul_one]
        have hd2 : (Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m).leadingCoeff
            = B.leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
        by_cases hB₁0 : B₁ = 0
        · rw [hB₁0, natDegree_zero]
          omega
        have hq0 : Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m ≠ 0 :=
          fun h => by
            rw [h, natDegree_zero] at hd1
            omega
        have hlt' := degree_sub_lt_left (p := B)
          (q := Polynomial.C B.leadingCoeff * (X - Polynomial.C (⟨z₀, hz₀⟩ : k)) ^ m)
          (by rw [degree_eq_natDegree hB0, degree_eq_natDegree hq0, hd1, hN]) hB0 hd2.symm
        rw [← hB₁] at hlt'
        have := natDegree_lt_natDegree hB₁0 hlt'
        rwa [hN] at this
      have hcos₁ := isCriticalCoset_move p hcos (zero_mem _) hdv
      have e1 : aeval z B + ((0 : Ω) ^ p - a * 0) + d = aeval z B₁ := by
        rw [hB₁z, zero_pow hp0]
        ring
      rw [e1] at hcos₁
      obtain ⟨c₁, hc₁, d₁, hd₁, b₀, hb₀, b₁, hb₁, heq⟩ := ih _ hdeg B₁ hcos₁ rfl
      refine ⟨c₁, hc₁, d + d₁, Valuation.map_add_lt _ hdv hd₁, b₀, hb₀, b₁, hb₁, ?_⟩
      rw [← heq, hB₁z]
      ring

/-- **The normal form** (Volume 9, Proposition 7.13.25 of the handbook, which is the type 4 case of [Tem3, Proposition 6.2.4], and Proposition 1.13 of the route C report). Let `k` be perfect, let `z` be a split coordinate over `k` at the distance `ρ`, and let `K` be the closure of `k(z)`. Let `a ∈ {0, 1}` and `s > 0`, with `s = 1` if `a = 1`. Let `b ∈ K` such that `g (T) = T ^ p - a T + b` satisfies (C1) over `K`. Then there are `c ∈ K` and `d` with `v d < s` such that `b* = b + (c ^ p - a c) + d` is `b₀ + b₁ z` with `b₀, b₁ ∈ k`. So `b* ∈ k` if `b₁ = 0`, and `K` is the closure of `k(b*)` if `b₁ ≠ 0`. The new polynomial satisfies (C1) by `isCriticalCoset_move`, and its value at `x` is `g (x + c) + d` by `pow_sub_mul_add_move`. -/
theorem exists_normalForm (hz : IsSplitAt k z ρ) (hkp : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {a : Ω}
    (ha : a = 0 ∨ a = 1) {s : ℝ≥0} (hs0 : 0 < s) (hs1 : a = 1 → s = 1) {b : Ω}
    (hb : b ∈ adjoinClosure k z) (hcos : IsCriticalCoset p (adjoinClosure k z) a b s) :
    ∃ c ∈ adjoinClosure k z, ∃ d : Ω, Valued.v d < s ∧
      ∃ b₀ ∈ k, ∃ b₁ ∈ k, b + (c ^ p - a * c) + d = b₀ + b₁ * z := by
  obtain ⟨B, hB⟩ := exists_aeval_near hz hb hs0
  have hcos₁ := isCriticalCoset_move p hcos (zero_mem _) hB
  have e1 : b + ((0 : Ω) ^ p - a * 0) + (aeval z B - b) = aeval z B := by
    rw [zero_pow hp.out.ne_zero]
    ring
  rw [e1] at hcos₁
  obtain ⟨c, hc, d, hd, b₀, hb₀, b₁, hb₁, heq⟩ := exists_move_poly p hz hkp ha hs0 hs1 B hcos₁
  exact ⟨c, hc, (aeval z B - b) + d, Valuation.map_add_lt _ hB hd, b₀, hb₀, b₁, hb₁,
    by rw [← heq]; ring⟩

end NormalForm

end T3CosetNormalForm

end Singularity
