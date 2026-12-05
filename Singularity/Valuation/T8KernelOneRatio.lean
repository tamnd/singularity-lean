/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The ratio bound of case (R) of the kernel K1

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the arithmetic of the ratio bound `R ≤ 15/2` of case (R) of the kernel K1. The sources are Sections 11 and 12 of the research note on Core R of the kernel K1, in the form that the referee reports on Sections 11 and 12 of that note approve.

The polynomial of case (R) is `F_R = z^p + (w^2 - y^3)^2 + x w^5`, and `f_0 = z^p + (w^2 - y^3)^2`. For a center `c` of a product sequence, the ratio of `c` is `R = v_c(H) / v_c(y)`, with `v_c(H) = min(v_c(f_0), 5 v_c(w))` (Lemma 11.1 of the note). The bound `R ≤ 15/2` gives the order hypothesis `8 v_c(y) > v_c(H)` of Theorem 12.16.27 of the handbook, with `b = 8`.

## Main definitions and results

* `ratio_bound`: Theorem 11.2 of the note, for an additive valuation with values in `WithTop ℤ`. If `R > 15/2`, then `2 v(w) > 3 v(y)`, `v(z^p + y^6) > 6 v(y)`, `p v(z) = 6 v(y)`, and `p` divides `v(y)`.
* `not_ratio_gt_of_not_dvd`: Theorem 11.2, the consequence. If `p` does not divide `v(y)`, then `R ≤ 15/2`.
* `vf`, `bexp`: the value `min(Nc, 4b, 2b + 3a, 6a)` of `f_0` for the monomial valuation with weights `(a, b, c)` on `(y, w, z)`, and the `B`-exponent `5b - vf` (Section 12.2 of the note).
* `vf_eq_min`, `le_bexp`, `vf_le_six_mul`, `min_vf_le_six_mul`: Lemma 11.5, part 1. The term `w^2 y^3` is never needed, the `B`-exponent is at least `b`, and `R ≤ 6` for a monomial valuation.
* `vf_cusp`, `bexp_cusp`, `two_le_alpha_iff`, `alpha_thirteen`: Lemma 11.5, part 2, with the fix of the referee: on the cusp plane `ν = (2k, 3k, c)` the curve is bad if and only if `pc ≥ 12k + 2`. For `p = 13` and `ν = (2, 3, 1)` the exponent `α = pc - 12k` is `1`.
* `prime_mod_twelve`, `cornerRay_one`, `cornerRay_five`, `cornerRay_seven`, `cornerRay_eleven`, `lt_cornerRay`: Lemma 11.5, part 3. The smallest clean corner ray `(⌈p/6⌉, ⌈p/4⌉, 1)` by `p` mod 12.
* `cusp_ray_value`, `two_mul_vH_le`, `vH_lt_eight_mul`, `two_le_vy`: Lemma 12.10. At a center on two rays of the cusp plane, `v(w) = (3/2) v(y)`, so `2 v(H) ≤ 15 v(y)` and `v(H) < 8 v(y)`, with the line of the referee on `v(y) > 0`.
* `lt_mul_of_two_mul_le`, `not_seven_order`: Corollary 11.3. `R ≤ 15/2` gives `b v(y) > v(H)` for `b ≥ 8`, and the center `ℓ3` with `v(y) = 2` and `v(H) = 14` shows that `b = 7` fails.

## The corrections of the referees

* Lemma 11.5, part 2, says that the curve is bad if `pc > 12k`. The referee of Section 11 (item H6) shows that it is bad if and only if `pc ≥ 12k + 2`. Here `two_le_alpha_iff` and `alpha_thirteen` state the corrected form. The local computation is `cusp_singular_iff` in `Singularity/Valuation/T8KernelOneCharts.lean`.
* Lemma 12.10 needs `v(y) > 0` for the order condition. The referee of Section 12 (item H1) adds this line: the only ray on the cusp plane with `a = 0` is `ez`, and it has no steps. Here `two_le_vy` gives `v(y) ≥ 2`.

## References

* The research note on Core R of the kernel K1, Lemmas 11.1, 11.5 and 12.10, Theorem 11.2 and Corollary 11.3.
* The referee reports on Sections 11 and 12 of that note, items H1, H2, H3 and H6 of Section 11 and item H1 of Section 12.
* The handbook, Volume 9, Section 12.16, items 12.16.68 to 12.16.81, and Section 12.22.
-/

namespace Singularity.T8KernelOneRatio

section Valuation

variable {R : Type*} [CommRing R] (v : AddValuation R (WithTop ℤ))

/-- The multiple `n • a` of an integer in `WithTop ℤ` is the integer `n * a`. -/
theorem nsmul_coe (n : ℕ) (a : ℤ) : n • (a : WithTop ℤ) = ((n * a : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

/-- An additive valuation is not negative on `2`. -/
theorem zero_le_two : (0 : WithTop ℤ) ≤ v 2 := by
  have h := v.map_add 1 1
  rw [v.map_one, min_self, one_add_one_eq_two] at h
  exact h

/-- If `2 v(w) > 3 v(y)`, then `v(w^2 (w^2 - 2 y^3)) > 6 v(y)`. This is a step of the proof of Theorem 11.2 of the note. -/
theorem lt_val_mul_sub {y w : R} {ny nw : ℤ} (hy : v y = ny) (hw : v w = nw)
    (h : 3 * ny < 2 * nw) :
    (((6 * ny + 1 : ℤ)) : WithTop ℤ) ≤ v (w ^ 2 * (w ^ 2 - 2 * y ^ 3)) := by
  have hw2 : v (w ^ 2) = ((2 * nw : ℤ) : WithTop ℤ) := by
    rw [v.map_pow, hw, nsmul_coe]
    norm_cast
  have hy3 : ((3 * ny : ℤ) : WithTop ℤ) ≤ v (2 * y ^ 3) := by
    rw [v.map_mul, v.map_pow, hy, nsmul_coe]
    have h2 := zero_le_two v
    calc ((3 * ny : ℤ) : WithTop ℤ) = 0 + (((3 : ℕ) * ny : ℤ) : WithTop ℤ) := by
          rw [zero_add]
          norm_cast
      _ ≤ v 2 + (((3 : ℕ) * ny : ℤ) : WithTop ℤ) := add_le_add h2 le_rfl
  have hX : ((3 * ny : ℤ) : WithTop ℤ) ≤ v (w ^ 2 - 2 * y ^ 3) := by
    refine le_trans (le_min ?_ hy3) (v.map_sub _ _)
    rw [hw2]
    exact_mod_cast h.le
  rw [v.map_mul, hw2]
  calc ((6 * ny + 1 : ℤ) : WithTop ℤ) ≤ ((2 * nw + 3 * ny : ℤ) : WithTop ℤ) := by
        exact_mod_cast (by omega : 6 * ny + 1 ≤ 2 * nw + 3 * ny)
    _ = ((2 * nw : ℤ) : WithTop ℤ) + ((3 * ny : ℤ) : WithTop ℤ) := by norm_cast
    _ ≤ ((2 * nw : ℤ) : WithTop ℤ) + v (w ^ 2 - 2 * y ^ 3) := add_le_add le_rfl hX

/-- **Theorem 11.2 of the note (the ratio bound).** Let `v` be an additive valuation with values in `WithTop ℤ`, with `v(y) = ny ≥ 0`, `v(w) = nw` and `v(z) = nz`. Let `p ≥ 5` be a prime. Assume that `R = min(v(f_0), 5 v(w)) / v(y) > 15/2`, in the form `15 v(y) < 2 v(f_0)` and `15 v(y) < 10 v(w)`. Then:
1. `2 v(w) > 3 v(y)`;
2. `v(z^p + y^6) > 6 v(y)`;
3. `p v(z) = 6 v(y)`, so `p` divides `v(y)`.

The note asks `p ≥ 7`. The proof only uses that `p` is prime to `6`. -/
theorem ratio_bound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {y w z : R} {ny nw nz : ℤ}
    (hy : v y = ny) (hw : v w = nw) (hz : v z = nz) (hny : 0 ≤ ny)
    (hf : ((15 * ny : ℤ) : WithTop ℤ) < 2 • v (z ^ p + (w ^ 2 - y ^ 3) ^ 2))
    (hw5 : 15 * ny < 2 * (5 * nw)) :
    3 * ny < 2 * nw ∧ ((6 * ny : ℤ) : WithTop ℤ) < v (z ^ p + y ^ 6) ∧
      (p : ℤ) * nz = 6 * ny ∧ (p : ℤ) ∣ ny := by
  have h1 : 3 * ny < 2 * nw := by omega
  have hQ := lt_val_mul_sub v hy hw h1
  have hF : ((6 * ny + 1 : ℤ) : WithTop ℤ) ≤ v (z ^ p + (w ^ 2 - y ^ 3) ^ 2) := by
    by_cases htop : v (z ^ p + (w ^ 2 - y ^ 3) ^ 2) = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 htop
      rw [← hm, nsmul_coe] at hf
      rw [← hm]
      have hf' : 15 * ny < (2 : ℕ) * m := by exact_mod_cast hf
      exact_mod_cast (by push_cast at hf'; omega : 6 * ny + 1 ≤ m)
  have hS : ((6 * ny + 1 : ℤ) : WithTop ℤ) ≤ v (z ^ p + y ^ 6) := by
    have he : z ^ p + y ^ 6 = (z ^ p + (w ^ 2 - y ^ 3) ^ 2) - w ^ 2 * (w ^ 2 - 2 * y ^ 3) := by
      ring
    rw [he]
    exact le_trans (le_min hF hQ) (v.map_sub _ _)
  have h3 : ((6 * ny : ℤ) : WithTop ℤ) < v (z ^ p + y ^ 6) :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 6 * ny < 6 * ny + 1)) hS
  have h2 : (p : ℤ) * nz = 6 * ny := by
    by_contra hne
    have hzp : v (z ^ p) = ((p * nz : ℤ) : WithTop ℤ) := by
      rw [v.map_pow, hz, nsmul_coe]
    have hy6 : v (y ^ 6) = ((6 * ny : ℤ) : WithTop ℤ) := by
      rw [v.map_pow, hy, nsmul_coe]
      norm_cast
    have hd : v (z ^ p) ≠ v (y ^ 6) := by
      rw [hzp, hy6]
      exact_mod_cast hne
    have hmin := v.map_add_of_distinct_val hd
    have hle : v (z ^ p + y ^ 6) ≤ ((6 * ny : ℤ) : WithTop ℤ) := by
      rw [hmin, ← hy6]
      exact min_le_right _ _
    exact absurd h3 (not_lt.2 hle)
  refine ⟨h1, h3, h2, ?_⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ 6 * ny := Dvd.intro nz h2
  have hn6 : ¬ (p : ℤ) ∣ 6 := by
    intro h6
    have h6' : p ∣ 6 := by exact_mod_cast h6
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) h6'
    interval_cases p <;> simp_all (config := { decide := true })
  exact (hpZ.dvd_or_dvd hdvd).resolve_left hn6

/-- **Theorem 11.2 of the note, the consequence.** If the prime `p ≥ 5` does not divide `v(y)`, then `R ≤ 15/2`: the two inequalities `15 v(y) < 2 v(f_0)` and `15 v(y) < 10 v(w)` do not both hold. -/
theorem not_ratio_gt_of_not_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {y w z : R} {ny nw nz : ℤ}
    (hy : v y = ny) (hw : v w = nw) (hz : v z = nz) (hny : 0 ≤ ny) (hndvd : ¬ (p : ℤ) ∣ ny) :
    ¬ (((15 * ny : ℤ) : WithTop ℤ) < 2 • v (z ^ p + (w ^ 2 - y ^ 3) ^ 2) ∧
      15 * ny < 2 * (5 * nw)) := by
  rintro ⟨hf, hw5⟩
  exact hndvd (ratio_bound v hp hp5 hy hw hz hny hf hw5).2.2.2

end Valuation

section Toric

/-- The value `vf(N, ρ) = min(Nc, 4b, 2b + 3a, 6a)` of `f_0 = z^N + (w^2 - y^3)^2` for the monomial valuation with weights `ρ = (a, b, c)` on `(y, w, z)`. It is the minimum over the monomials `z^N`, `w^4`, `w^2 y^3` and `y^6` (Section 12.2 of the note). -/
def vf (N a b c : ℤ) : ℤ := min (min (N * c) (4 * b)) (min (2 * b + 3 * a) (6 * a))

/-- The `B`-exponent `bexp(N, ρ) = 5b - vf(N, ρ)` of the divisor `E_ρ` (Section 12.2 of the note). -/
def bexp (N a b c : ℤ) : ℤ := 5 * b - vf N a b c

/-- **Lemma 11.5 of the note, part 1.** The term `w^2 y^3` is not needed: `vf(N, ρ) = min(Nc, 4b, 6a)`, because `2b + 3a ≥ min(4b, 6a)`. -/
theorem vf_eq_min (N a b c : ℤ) : vf N a b c = min (min (N * c) (4 * b)) (6 * a) := by
  unfold vf
  generalize N * c = X
  simp only [min_def]
  split_ifs <;> omega

/-- `vf(N, ρ) ≤ 4b`. -/
theorem vf_le_four_mul (N a b c : ℤ) : vf N a b c ≤ 4 * b :=
  min_le_of_left_le (min_le_right _ _)

/-- `vf(N, ρ) ≤ 6a`. -/
theorem vf_le_six_mul (N a b c : ℤ) : vf N a b c ≤ 6 * a :=
  min_le_of_right_le (min_le_right _ _)

/-- **Lemma 11.5 of the note, part 1.** The `B`-exponent of a toric divisor is at least `b`. So it is at least `1` if `b ≥ 1`. -/
theorem le_bexp (N a b c : ℤ) : b ≤ bexp N a b c := by
  unfold bexp
  have := vf_le_four_mul N a b c
  omega

/-- **Lemma 11.5 of the note, part 1, and Theorem 11.2, the last sentence.** For a monomial valuation, `v(H) = min(vf, 5b) ≤ 6a = 6 v(y)`. So `R ≤ 6`. -/
theorem min_vf_le_six_mul (N a b c : ℤ) : min (vf N a b c) (5 * b) ≤ 6 * a :=
  min_le_of_left_le (vf_le_six_mul N a b c)

/-- On the cusp plane `2b = 3a`, that is `ρ = (2k, 3k, c)`, the three monomials `w^4`, `w^2 y^3` and `y^6` have the same value `12k`. So `vf(N, ρ) = min(Nc, 12k)`. -/
theorem vf_cusp (N k c : ℤ) : vf N (2 * k) (3 * k) c = min (N * c) (12 * k) := by
  unfold vf
  have e1 : 4 * (3 * k) = 12 * k := by ring
  have e2 : 2 * (3 * k) + 3 * (2 * k) = 12 * k := by ring
  have e3 : 6 * (2 * k) = 12 * k := by ring
  rw [e1, e2, e3, min_self, min_assoc, min_self]

/-- On the cusp plane, if `Nc ≥ 12k`, then the `B`-exponent is `β = 3k` (Section 12.2 of the note). -/
theorem bexp_cusp {N k c : ℤ} (h : 12 * k ≤ N * c) : bexp N (2 * k) (3 * k) c = 3 * k := by
  unfold bexp
  rw [vf_cusp, min_eq_right h]
  ring

/-- **Lemma 11.5 of the note, part 2, with the fix of the referee.** Put `α = pc - 12k`. The curve on `E_ν` is bad if and only if `α ≥ 2`, that is `pc ≥ 12k + 2`. The local computation is `cusp_singular_iff` in `T8KernelOneCharts`. -/
theorem two_le_alpha_iff (p k c : ℤ) : 2 ≤ p * c - 12 * k ↔ 12 * k + 2 ≤ p * c := by
  omega

/-- The example of the referee: for `p = 13` and `ν = (2, 3, 1)`, `α = pc - 12k = 1`. So `pc > 12k`, but the curve is not bad. -/
theorem alpha_thirteen : (13 : ℤ) * 1 - 12 * 1 = 1 ∧ vf 13 2 3 1 = 12 := by
  refine ⟨by norm_num, ?_⟩
  unfold vf
  norm_num

/-- A prime `p ≥ 5` is `1`, `5`, `7` or `11` mod `12`. -/
theorem prime_mod_twelve {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

/-- **Lemma 11.5 of the note, part 3.** For each odd `p`, the corner ray `(a, b, 1)` with `a = ⌈p/6⌉ = (p + 5)/6` and `b = ⌈p/4⌉ = (p + 3)/4` satisfies `6(a - 1) < p < 6a` and `4(b - 1) < p < 4b`. So `p < min(4b, 2b + 3a, 6a)`, and the corner point is not in `V(A_N)`. -/
theorem lt_cornerRay {p : ℕ} (h2 : p % 2 = 1) :
    6 * ((p + 5) / 6) - 6 < p ∧ p < 6 * ((p + 5) / 6) ∧
      4 * ((p + 3) / 4) - 4 < p ∧ p < 4 * ((p + 3) / 4) ∧
      p < 2 * ((p + 3) / 4) + 3 * ((p + 5) / 6) := by
  omega

/-- **Lemma 11.5 of the note, part 3, for `p ≡ 1 mod 12`.** The corner ray is `((p + 5)/6, (p + 3)/4, 1)`, and the divisions are exact. -/
theorem cornerRay_one {p : ℕ} (h : p % 12 = 1) :
    6 * ((p + 5) / 6) = p + 5 ∧ 4 * ((p + 3) / 4) = p + 3 := by
  omega

/-- **Lemma 11.5 of the note, part 3, for `p ≡ 5 mod 12`.** The corner ray is `((p + 1)/6, (p + 3)/4, 1)`. -/
theorem cornerRay_five {p : ℕ} (h : p % 12 = 5) :
    6 * ((p + 1) / 6) = p + 1 ∧ 4 * ((p + 3) / 4) = p + 3 ∧ (p + 1) / 6 = (p + 5) / 6 := by
  omega

/-- **Lemma 11.5 of the note, part 3, for `p ≡ 7 mod 12`.** The corner ray is `((p + 5)/6, (p + 1)/4, 1)`. -/
theorem cornerRay_seven {p : ℕ} (h : p % 12 = 7) :
    6 * ((p + 5) / 6) = p + 5 ∧ 4 * ((p + 1) / 4) = p + 1 ∧ (p + 1) / 4 = (p + 3) / 4 := by
  omega

/-- **Lemma 11.5 of the note, part 3, for `p ≡ 11 mod 12`.** The corner ray is `((p + 1)/6, (p + 1)/4, 1)`. -/
theorem cornerRay_eleven {p : ℕ} (h : p % 12 = 11) :
    6 * ((p + 1) / 6) = p + 1 ∧ 4 * ((p + 1) / 4) = p + 1 ∧
      (p + 1) / 6 = (p + 5) / 6 ∧ (p + 1) / 4 = (p + 3) / 4 := by
  omega

end Toric

section CuspPlane

/-- **Lemma 12.10 of the note, part 2.** Let `c` be a center with local ray `(n₁, n₂, n₃)` at a point of `E_ρ ∩ E_ρ'`, with `ρ = (a, b, _)` and `ρ' = (a', b', _)` on the cusp plane (`2b = 3a` and `2b' = 3a'`). Then `v_c(y) = n₁ a + n₂ a'` and `v_c(w) = n₁ b + n₂ b'` satisfy `2 v_c(w) = 3 v_c(y)`. -/
theorem cusp_ray_value {a a' b b' n₁ n₂ : ℤ} (hb : 2 * b = 3 * a) (hb' : 2 * b' = 3 * a') :
    2 * (n₁ * b + n₂ * b') = 3 * (n₁ * a + n₂ * a') := by
  linear_combination n₁ * hb + n₂ * hb'

/-- **Lemma 12.10 of the note, part 2.** In the setting of `cusp_ray_value`, `v_c(H) ≤ 5 v_c(w)` (Lemma 11.1) gives `2 v_c(H) ≤ 15 v_c(y)`, that is `R ≤ 15/2`. -/
theorem two_mul_vH_le {a a' b b' n₁ n₂ vH : ℤ} (hb : 2 * b = 3 * a) (hb' : 2 * b' = 3 * a')
    (hH : vH ≤ 5 * (n₁ * b + n₂ * b')) : 2 * vH ≤ 15 * (n₁ * a + n₂ * a') := by
  have := cusp_ray_value (n₁ := n₁) (n₂ := n₂) hb hb'
  linarith

/-- **The line of the referee on `v(y) > 0` (Section 12, item H1).** A ray `(a, b, c)` on the cusp plane with `a > 0` has `a ≥ 2`, since `a` is even. The only ray on the cusp plane with `a = 0` has `b = 0`, so it is `ez`. If the local ray has `n₁ ≥ 1` and the rays have `a > 0` and `a' ≥ 0`, then `v_c(y) = n₁ a + n₂ a' ≥ 2`. -/
theorem two_le_vy {a a' b n₁ n₂ : ℤ} (hb : 2 * b = 3 * a) (ha : 0 < a) (ha' : 0 ≤ a')
    (hn₁ : 1 ≤ n₁) (hn₂ : 0 ≤ n₂) : 2 ≤ n₁ * a + n₂ * a' := by
  have h2 : 2 ≤ a := by omega
  nlinarith

/-- A ray on the cusp plane with `a = 0` has `b = 0`. -/
theorem cusp_eq_zero {a b : ℤ} (hb : 2 * b = 3 * a) (ha : a = 0) : b = 0 := by
  omega

/-- **Lemma 12.10 of the note, the conclusion.** If `2 v(H) ≤ 15 v(y)` and `v(y) > 0`, then `v(H) < 8 v(y)`. This is the order hypothesis of Corollary 11.3 with `b = 8`. -/
theorem vH_lt_eight_mul {a a' b b' n₁ n₂ vH : ℤ} (hb : 2 * b = 3 * a) (hb' : 2 * b' = 3 * a')
    (hH : vH ≤ 5 * (n₁ * b + n₂ * b')) (hy : 0 < n₁ * a + n₂ * a') :
    vH < 8 * (n₁ * a + n₂ * a') := by
  have := two_mul_vH_le hb hb' hH
  linarith

/-- **Corollary 11.3 of the note, the order condition.** If `2 v(H) ≤ 15 v(y)`, `v(y) > 0` and `b ≥ 8`, then `b v(y) > v(H)`. -/
theorem lt_mul_of_two_mul_le {vH vy b : ℤ} (h : 2 * vH ≤ 15 * vy) (hy : 0 < vy) (hb : 8 ≤ b) :
    vH < b * vy := by
  nlinarith

/-- **Corollary 11.3 of the note, the bound `b ≥ 8` is sharp for this method.** The center `ℓ3` has `v(y) = 2` and `v(H) = 14`, so `R = 7`, and `7 v(y) > v(H)` fails. -/
theorem not_seven_order : ¬ ((14 : ℤ) < 7 * 2) ∧ (14 : ℤ) < 8 * 2 := by
  norm_num

end CuspPlane

end Singularity.T8KernelOneRatio
