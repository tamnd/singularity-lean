/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TaylorMap

/-!
# The flag `(1, u + c u^p, u^2)` does not occur

This file is item G4-L1 of the plan for the proof of Statement F (issue #1434), the algebraic core of Theorem 2 of comment 7628781565 on that issue, with Steps 2 to 4 of comment 7623003034. It belongs to the case (I-b) of the descent on levels (Section 19.3, subsection "The descent on levels"). The statement is abstract and uses no level data.

Let `L` be a field of characteristic `p ≥ 3` with a `p`-basis `(x_0, x_1)`, and let `Θ : L → Ω[[U]]` be a ring map into power series over a valued field `Ω`, with constant terms `θ`. Assume that `Θ(x_0)` is constant, that the nonconstant coefficients of every `Θ(y)` are uniformly smaller than `|θ(y)|` (this is (E3)), and that `τ = Θ(x_1) - θ(x_1)` has no terms below `U^q`. The flag of the title is the statement that, for some `A₁₁, A₂₁, A₂₂ ∈ Ω`, the coefficients of `A₁₁ τ` are close to `λ (U^q + c U^(pq))` and those of `A₂₁ τ + A₂₂ (Θ(h₂) - θ(h₂))` are close to `ν U^(2q) + μ (U^q + c U^(pq))`, with `|λ| = |c| = |ν| = 1` and `|μ| ≤ 1`. Here close means that the difference is below `1` in absolute value. The flag does not occur.

## Main results

* `Singularity.Model.Frame.valuation_le_of_coeff_sum`: the isometry of the substitution of an integral series `α = U^q + ...`. If the coefficients of `∑_m b_m α^m` of positive degree are at most `δ`, then so are the `b_m` with `m ≥ 1`.
* `Singularity.Model.Frame.coeff_eq_sum_taylor`: the Taylor formula `Θ(g) = ∑_m θ(D^[m] g) τ^m`, where `D^[m]` are the Hasse derivatives along `x_1`.
* `Singularity.Model.Frame.false_of_flag`: the flag does not occur.

## Proof

By the Taylor formula `Θ(g) = ∑_m θ(D^[m] g) τ^m`. Put `ρ = τ_q` and `α = τ / ρ`, so that `α ≡ U^q + c U^(pq)` and `Θ(g) = ∑_m b_m(g) α^m` with `b_m(g) = θ(D^[m] g) ρ^m`. The substitution of `α` is isometric, so (E3) gives `|θ(D^[m] g)| |ρ|^m < |θ(g)|` for `g ≠ 0` and `m ≥ 1`. Write the second flag vector as `∑_m β_m α^m`. For `1 ≤ D ≤ p + 1` the coefficient of `U^(Dq)` in `α^m` is close to `1` if `m = D`, to `m c` if `m + p - 1 = D`, and to `0` otherwise. Comparing the coefficients at `U^q`, `U^(2q)`, `U^(pq)` and `U^((p+1)q)` gives `β_1 ≈ μ`, `β_2 ≈ ν`, `β_p + c β_1 ≈ μ c` and `β_(p+1) + 2c β_2 ≈ 0`, so `|β_p| < 1 = |β_(p+1)|`. Here `p` is odd, so `|2| = 1`. On the other hand `D^[1] D^[p] h₂ = (p + 1) D^[p+1] h₂ = D^[p+1] h₂`, and the bound above for `g = D^[p] h₂` and `m = 1` gives `|β_(p+1)| < |β_p|`, a contradiction.
-/

open NNReal

noncomputable section

namespace Singularity.Model.Frame

section Series

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

open PowerSeries

/-- A product of series with integral coefficients has integral coefficients. -/
theorem valuation_coeff_mul_le_one {f g : PowerSeries Ω} (hf : ∀ n, v (coeff n f) ≤ 1)
    (hg : ∀ n, v (coeff n g) ≤ 1) (n : ℕ) : v (coeff n (f * g)) ≤ 1 := by
  rw [coeff_mul]
  refine v.map_sum_le fun ij _ => ?_
  rw [map_mul]
  exact mul_le_one' (hf _) (hg _)

/-- A power of a series with integral coefficients has integral coefficients. -/
theorem valuation_coeff_pow_le_one {f : PowerSeries Ω} (hf : ∀ n, v (coeff n f) ≤ 1) (m n : ℕ) :
    v (coeff n (f ^ m)) ≤ 1 := by
  induction m generalizing n with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ m ih => rw [pow_succ]; exact valuation_coeff_mul_le_one v ih hf n

/-- An integral series times a series with small coefficients has small coefficients. -/
theorem valuation_coeff_mul_lt_one {f g : PowerSeries Ω} (hf : ∀ n, v (coeff n f) ≤ 1)
    (hg : ∀ n, v (coeff n g) < 1) (n : ℕ) : v (coeff n (f * g)) < 1 := by
  rw [coeff_mul]
  refine v.map_sum_lt one_ne_zero fun ij _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (hf _)).trans_lt (hg _)

/-- If two integral series are coefficientwise close, so are their powers. -/
theorem valuation_coeff_pow_sub_pow_lt_one {f g : PowerSeries Ω} (hf : ∀ n, v (coeff n f) ≤ 1)
    (hg : ∀ n, v (coeff n g) ≤ 1) (hfg : ∀ n, v (coeff n (f - g)) < 1) (m n : ℕ) :
    v (coeff n (f ^ m - g ^ m)) < 1 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have h : f ^ (m + 1) - g ^ (m + 1) = f * (f ^ m - g ^ m) + g ^ m * (f - g) := by ring
    rw [h, map_add]
    exact v.map_add_lt (valuation_coeff_mul_lt_one v hf ih n)
      (valuation_coeff_mul_lt_one v (valuation_coeff_pow_le_one v hg m) hfg n)

/-- An element close to an element of absolute value at most `1` has absolute value at most `1`. -/
theorem valuation_le_one_of_sub_lt {a b : Ω} (h : v (a - b) < 1) (hb : v b ≤ 1) : v a ≤ 1 := by
  rw [← sub_add_cancel a b]
  exact (v.map_add _ _).trans (max_le h.le hb)

/-- The coefficients of `α^m` below `U^(qm)` vanish when `α` has no terms below `U^q`. -/
theorem coeff_pow_of_lt {α : PowerSeries Ω} {q : ℕ} (hlow : ∀ m < q, coeff m α = 0) {m n : ℕ}
    (h : n < q * m) : coeff n (α ^ m) = 0 := by
  obtain ⟨β, rfl⟩ := X_pow_dvd_iff.2 hlow
  rw [mul_pow, ← pow_mul, coeff_X_pow_mul', ite_eq_right (not_le.2 h)]

/-- The coefficient of `α^m` at `U^(qm)` is `1` when `α = U^q + ...`. -/
theorem coeff_pow_self {α : PowerSeries Ω} {q : ℕ} (hlow : ∀ m < q, coeff m α = 0)
    (hq : coeff q α = 1) (m : ℕ) : coeff (q * m) (α ^ m) = 1 := by
  obtain ⟨β, rfl⟩ := X_pow_dvd_iff.2 hlow
  rw [mul_pow, ← pow_mul, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at hq
  rw [hq, one_pow]

/-- **The substitution of `α` is isometric** (Theorem 2, Step 2 of comment 7628781565). Let `α` be
an integral series with no terms below `U^q` and coefficient `1` at `U^q`. If the coefficients of
positive degree of `∑_m b_m α^m` are at most `δ`, then `|b_m| ≤ δ` for every `m ≥ 1`. -/
theorem valuation_le_of_coeff_sum {α : PowerSeries Ω} {q : ℕ} (hq : 0 < q)
    (hlow : ∀ m < q, coeff m α = 0) (hαq : coeff q α = 1) (hα : ∀ n, v (coeff n α) ≤ 1)
    (b : ℕ → Ω) (δ : ℝ≥0)
    (hb : ∀ n, 1 ≤ n → v (∑ m ∈ Finset.range (n + 1), b m * coeff n (α ^ m)) ≤ δ) :
    ∀ m, 1 ≤ m → v (b m) ≤ δ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hqm : m ≤ q * m := Nat.le_mul_of_pos_left m hq
  have hmem : m ∈ Finset.range (q * m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hqm)
  have h := hb (q * m) (le_trans hm hqm)
  rw [← Finset.add_sum_erase _ _ hmem, coeff_pow_self hlow hαq, mul_one] at h
  have hrest : v (∑ m' ∈ (Finset.range (q * m + 1)).erase m, b m' * coeff (q * m) (α ^ m')) ≤ δ := by
    refine v.map_sum_le fun m' hm' => ?_
    obtain ⟨hne, -⟩ := Finset.mem_erase.1 hm'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rcases Nat.eq_zero_or_pos m' with rfl | hpos
      · rw [pow_zero, coeff_one, ite_eq_right (by positivity), mul_zero, map_zero]
        exact zero_le
      · rw [map_mul]
        exact (mul_le_mul' (ih m' hlt hpos) (valuation_coeff_pow_le_one v hα m' _)).trans_eq
          (mul_one δ)
    · rw [coeff_pow_of_lt hlow (by nlinarith), mul_zero, map_zero]
      exact zero_le
  calc v (b m) = v ((b m + ∑ m' ∈ (Finset.range (q * m + 1)).erase m,
        b m' * coeff (q * m) (α ^ m')) - ∑ m' ∈ (Finset.range (q * m + 1)).erase m,
        b m' * coeff (q * m) (α ^ m')) := by rw [add_sub_cancel_right]
    _ ≤ max _ _ := v.map_sub _ _
    _ ≤ δ := max_le h hrest

/-- `(1 + c U^e)^m ≡ 1 + m c U^e` modulo `U^(2e)`. -/
theorem exists_one_add_pow (c : Ω) (e m : ℕ) : ∃ R : PowerSeries Ω,
    (1 + C c * X ^ e) ^ m = 1 + C ((m : Ω) * c) * X ^ e + X ^ (2 * e) * R := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨C ((m : Ω) * c * c) + R * (1 + C c * X ^ e), ?_⟩
    rw [pow_succ, hR]
    simp only [map_mul, map_add, map_natCast, Nat.cast_succ, map_one]
    ring

/-- `|2| = 1` in a valued field of odd characteristic. -/
theorem valuation_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) [CharP Ω p] : v 2 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have h := congrArg (ZMod.castHom (dvd_refl p) Ω) (ZMod.pow_card_sub_one_eq_one h2)
  rw [map_pow, map_one, map_ofNat] at h
  have hv := congrArg v h
  rw [map_pow, map_one] at hv
  exact (pow_eq_one_iff_of_nonneg zero_le (by omega : p - 1 ≠ 0)).1 hv

/-- **The coefficients of `α^m` at multiples of `q`** (Theorem 2, Step 3). Let `α` be integral
with coefficients close to those of `U^q + c U^(pq)`, where `p ≥ 3`. For `1 ≤ D ≤ p + 1` and
`m ≥ 1`, the coefficient of `α^m` at `U^(Dq)` is close to `1` if `m = D`, to `m c` if
`m + p - 1 = D`, and to `0` otherwise. -/
theorem valuation_coeff_pow_sub_lt {α : PowerSeries Ω} {p q : ℕ} (hp3 : 3 ≤ p) (hq : 0 < q)
    {c : Ω} (hc : v c ≤ 1) (hα : ∀ n, v (coeff n α) ≤ 1)
    (hclose : ∀ n, v (coeff n α - ((if n = q then 1 else 0) + c * (if n = p * q then 1 else 0))) < 1)
    {D m : ℕ} (hD : D ≤ p + 1) (hm : 1 ≤ m) :
    v (coeff (D * q) (α ^ m) - (if m = D then 1 else if m + (p - 1) = D then (m : Ω) * c else 0))
      < 1 := by
  have hpq : q + (p - 1) * q = p * q := by
    rw [Nat.sub_mul, one_mul]
    have : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  set α₀ : PowerSeries Ω := X ^ q * (1 + C c * X ^ ((p - 1) * q)) with hα₀
  have hα₀c : ∀ n, coeff n α₀ = (if n = q then 1 else 0) + c * (if n = p * q then 1 else 0) := by
    intro n
    rw [hα₀, mul_add, mul_one, mul_left_comm, ← pow_add, hpq, map_add, coeff_C_mul, coeff_X_pow,
      coeff_X_pow]
  have hα₀i : ∀ n, v (coeff n α₀) ≤ 1 := by
    intro n
    rw [hα₀c]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · rw [map_mul]
      refine mul_le_one' hc ?_
      split_ifs <;> simp
  have hsmall : ∀ n, v (coeff n (α - α₀)) < 1 := fun n => by rw [map_sub, hα₀c]; exact hclose n
  have hexact : coeff (D * q) (α₀ ^ m) =
      if m = D then 1 else if m + (p - 1) = D then (m : Ω) * c else 0 := by
    rw [hα₀, mul_pow, ← pow_mul, coeff_X_pow_mul']
    by_cases hmD : m ≤ D
    · rw [ite_eq_left (by nlinarith), show D * q - q * m = (D - m) * q by rw [Nat.sub_mul, mul_comm q m]]
      obtain ⟨R, hR⟩ := exists_one_add_pow c ((p - 1) * q) m
      have hlt : (D - m) * q < 2 * ((p - 1) * q) := by
        have h' : D - m < 2 * (p - 1) := by omega
        generalize D - m = a at h'
        generalize p - 1 = b at h'
        nlinarith
      rw [hR, map_add, map_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul',
        ite_eq_right (not_le.2 hlt)]
      have h1 : (D - m) * q = 0 ↔ m = D := by
        rw [Nat.mul_eq_zero]
        constructor
        · rintro (h | h) <;> omega
        · intro h; left; omega
      have h2 : (D - m) * q = (p - 1) * q ↔ m + (p - 1) = D := by
        constructor
        · intro h; have := Nat.eq_of_mul_eq_mul_right hq h; omega
        · intro h; rw [show D - m = p - 1 by omega]
      simp only [h1, h2]
      split_ifs <;> first | (exfalso; omega) | ring
    · rw [ite_eq_right (by nlinarith), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← hexact, ← map_sub]
  exact valuation_coeff_pow_sub_pow_lt_one v hα hα₀i hsmall m _

end Series

section Taylor

variable {L Ω : Type*} [Field L] [Field Ω] {p : ℕ} [Fact p.Prime] [CharP L p] [CharP Ω p]

/-- **The Taylor formula** (Step 2 of comment 7623003034). Let `(x_0, x_1)` be a `p`-basis of `L`
and `Θ : L → Ω[[U]]` a ring map with constant terms `θ` and `Θ(x_0)` constant. Then
`Θ(g) = ∑_m θ(D^[m] g) τ^m` with `τ = Θ(x_1) - θ(x_1)`, where `D^[m] g` is the coefficient of
`X_1^m` in the Taylor map of `g`. -/
theorem coeff_eq_sum_taylor {x : Fin 2 → L} (hx : IsRingPBasis p x) (θ : L →+* Ω)
    (Θ : L →+* PowerSeries Ω) (hΘ0 : ∀ y, PowerSeries.constantCoeff (Θ y) = θ y)
    (hΘt : Θ (x 0) = PowerSeries.C (θ (x 0))) (g : L) (n : ℕ) :
    PowerSeries.coeff n (Θ g) = ∑ m ∈ Finset.range (n + 1),
      θ (MvPowerSeries.coeff (Finsupp.single 1 m) (hx.taylor g)) *
        PowerSeries.coeff n ((Θ (x 1) - PowerSeries.C (θ (x 1))) ^ m) := by
  set τ := Θ (x 1) - PowerSeries.C (θ (x 1)) with hτ
  have hτ0 : MvPowerSeries.constantCoeff τ = 0 := by
    change PowerSeries.constantCoeff τ = 0
    rw [hτ, map_sub, hΘ0, PowerSeries.constantCoeff_C, sub_self]
  let c : Fin 2 → MvPowerSeries Unit Ω := ![0, τ]
  have hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0 := by
    intro i
    fin_cases i
    · simp [c]
    · simpa [c] using hτ0
  have h1 : ∀ i, Θ (x i) = MvPowerSeries.C (θ (x i)) + c i := by
    intro i
    fin_cases i
    · show Θ (x 0) = MvPowerSeries.C (θ (x 0)) + 0
      rw [add_zero]
      exact hΘt
    · simp [c, hτ, PowerSeries.C_apply]
  have ha : MvPowerSeries.HasSubst c := MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have heq := hx.eq_subst_taylorMap θ (σ := Unit) (θ := Θ) hc hΘ0 h1 g
  have hlow : ∀ m < 1, PowerSeries.coeff m τ = 0 := by
    intro m hm
    rw [Nat.lt_one_iff.1 hm, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hτ0
  change MvPowerSeries.coeff (Finsupp.single () n) (Θ g) = _
  rw [heq, MvPowerSeries.coeff_subst ha]
  set F := hx.taylorMap θ g
  have hsupp : (Function.support fun d : Fin 2 →₀ ℕ => MvPowerSeries.coeff d F •
      MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun s e => c s ^ e)) ⊆
      ↑((Finset.range (n + 1)).image fun m => Finsupp.single (1 : Fin 2) m) := by
    intro d hd
    rw [Function.mem_support] at hd
    have h0 : d 0 = 0 := by
      by_contra h0
      apply hd
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h0) (by simp [c, h0]),
        map_zero, smul_zero]
    obtain ⟨k, rfl⟩ : ∃ k, d = Finsupp.single 1 k :=
      ⟨d 1, by ext i; fin_cases i <;> simp [h0]⟩
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le ?_)), rfl⟩
    by_contra hk
    apply hd
    rw [Finsupp.prod_single_index (h := fun s e => c s ^ e) (by simp)]
    change _ • PowerSeries.coeff n (τ ^ k) = 0
    rw [coeff_pow_of_lt hlow (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image fun _ _ _ _ h => Finsupp.single_injective _ h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.prod_single_index (h := fun s e => c s ^ e) (by simp), smul_eq_mul, hx.coeff_taylorMap]
  rfl

end Taylor

section Flag

open PowerSeries

/-- **The flag `(1, u + c u^p, u^2)` does not occur** (Theorem 2 of comment 7628781565 on
issue #1434, with Steps 2 to 4 of comment 7623003034). Let `L` be a field of characteristic
`p ≥ 3` with a `p`-basis `(x_0, x_1)`, and `Θ : L → Ω[[U]]` a ring map with constant terms `θ`
into power series over a valued field `Ω`. Assume that `Θ(x_0)` is constant, that the
coefficients of positive degree of every `Θ(y)`, `y ≠ 0`, are at most some `δ < |θ(y)|` (E3),
and that `τ = Θ(x_1) - θ(x_1)` has no terms below `U^q`. Then there are no `A₁₁, A₂₁, A₂₂`,
`h₂ ∈ L` and `λ, c, ν, μ` with `|λ| = |c| = |ν| = 1`, `|μ| ≤ 1` such that the coefficients of
`A₁₁ τ` are within less than `1` of those of `λ (U^q + c U^(pq))`, and those of
`A₂₁ τ + A₂₂ (Θ(h₂) - θ(h₂))` within less than `1` of those of `ν U^(2q) + μ (U^q + c U^(pq))`. -/
theorem false_of_flag {L Ω : Type*} [Field L] [Field Ω] {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    [CharP L p] [CharP Ω p] (v : Valuation Ω ℝ≥0) (x : Fin 2 → L) (hx : IsRingPBasis p x)
    (θ : L →+* Ω) (Θ : L →+* PowerSeries Ω)
    (hΘ0 : ∀ y, PowerSeries.constantCoeff (Θ y) = θ y)
    (hΘt : Θ (x 0) = PowerSeries.C (θ (x 0)))
    (hE3 : ∀ y ≠ 0, ∃ δ < v (θ y), ∀ m, 1 ≤ m → v (PowerSeries.coeff m (Θ y)) ≤ δ)
    (q : ℕ) (hq : 0 < q)
    (hlow : ∀ m, m < q → PowerSeries.coeff m (Θ (x 1) - PowerSeries.C (θ (x 1))) = 0)
    (A₁₁ A₂₁ A₂₂ lam c nu mu : Ω) (h₂ : L)
    (hlam : v lam = 1) (hc : v c = 1) (hnu : v nu = 1) (hmu : v mu ≤ 1)
    (hF1 : ∀ m, v (PowerSeries.coeff m (PowerSeries.C A₁₁ * (Θ (x 1) - PowerSeries.C (θ (x 1))))
        - lam * ((if m = q then 1 else 0) + c * (if m = p * q then 1 else 0))) < 1)
    (hF2 : ∀ m, v (PowerSeries.coeff m (PowerSeries.C A₂₁ * (Θ (x 1) - PowerSeries.C (θ (x 1)))
        + PowerSeries.C A₂₂ * (Θ h₂ - PowerSeries.C (θ h₂)))
        - (nu * (if m = 2 * q then 1 else 0)
          + mu * ((if m = q then 1 else 0) + c * (if m = p * q then 1 else 0)))) < 1) :
    False := by
  set τ := Θ (x 1) - C (θ (x 1)) with hτ
  set e : ℕ → Ω := fun m => (if m = q then 1 else 0) + c * (if m = p * q then 1 else 0) with he
  have hmq : ∀ a b : ℕ, a * q = b * q → a = b := fun a b h => Nat.eq_of_mul_eq_mul_right hq h
  have he_le : ∀ m, v (e m) ≤ 1 := by
    intro m
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · rw [map_mul, hc, one_mul]
      split_ifs <;> simp
  -- Step 1: `ρ = τ_q` and the normalised coordinate `α = τ / ρ`.
  set ρ := coeff q τ with hρ
  set u := A₁₁ * ρ with hu
  have hne : ∀ a b : ℕ, a ≠ b → a * q ≠ b * q := fun a b h h' => h (hmq a b h')
  have hqp : q ≠ p * q := by
    have := hne 1 p (by omega)
    rwa [one_mul] at this
  have hpq : p * q ≠ q := hqp.symm
  have hq2 : q ≠ 2 * q := by omega
  have h2q : 2 * q ≠ q := by omega
  have h2p : 2 * q ≠ p * q := hne 2 p (by omega)
  have hp2 : p * q ≠ 2 * q := h2p.symm
  have hs2 : (p + 1) * q ≠ 2 * q := hne (p + 1) 2 (by omega)
  have hs1 : (p + 1) * q ≠ q := by
    have := hne (p + 1) 1 (by omega)
    rwa [one_mul] at this
  have hsp : (p + 1) * q ≠ p * q := hne (p + 1) p (by omega)
  have heq : e q = 1 := by
    show (if q = q then (1 : Ω) else 0) + c * (if q = p * q then 1 else 0) = 1
    rw [ite_eq_left rfl, ite_eq_right hqp, mul_zero, add_zero]
  have hF1' : ∀ m, v (A₁₁ * coeff m τ - lam * e m) < 1 := fun m => by
    rw [← coeff_C_mul]; exact hF1 m
  have hvu : v u = 1 := by
    have h := hF1' q
    rw [heq, mul_one] at h
    rw [← hlam]
    exact v.map_eq_of_sub_lt (by rw [hlam]; exact h)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have hρ0 : ρ ≠ 0 := fun h => hu0 (by rw [hu, h, mul_zero])
  have hvuinv : v u⁻¹ = 1 := by rw [map_inv₀, hvu, inv_one]
  set α := C ρ⁻¹ * τ with hα
  have hτα : τ = C ρ * α := by
    rw [hα, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hρ0, map_one, one_mul]
  have hcoeffα : ∀ m, coeff m α = (A₁₁ * coeff m τ) * u⁻¹ := by
    intro m
    rw [hα, coeff_C_mul, hu]
    have hA : A₁₁ ≠ 0 := fun h => hu0 (by rw [hu, h, zero_mul])
    field_simp
  have hαint : ∀ m, v (coeff m α) ≤ 1 := by
    intro m
    rw [hcoeffα, map_mul, hvuinv, mul_one]
    exact valuation_le_one_of_sub_lt v (hF1' m) (by rw [map_mul, hlam, one_mul]; exact he_le m)
  have hαclose : ∀ m, v (coeff m α - e m) < 1 := by
    intro m
    have h : coeff m α - e m = ((A₁₁ * coeff m τ - lam * e m) - (u - lam) * e m) * u⁻¹ := by
      rw [hcoeffα]
      field_simp
      ring
    rw [h, map_mul, hvuinv, mul_one]
    refine v.map_sub_lt (hF1' m) ?_
    rw [map_mul]
    have h' := hF1' q
    rw [heq, mul_one] at h'
    exact (mul_le_of_le_one_right zero_le (he_le m)).trans_lt h'
  have hαlow : ∀ m < q, coeff m α = 0 := fun m hm => by rw [hα, coeff_C_mul, hlow m hm, mul_zero]
  have hαq : coeff q α = 1 := by rw [hα, coeff_C_mul, ← hρ, inv_mul_cancel₀ hρ0]
  -- Step 2: the Taylor formula in the coordinate `α`.
  set b : L → ℕ → Ω := fun y m =>
    θ (MvPowerSeries.coeff (Finsupp.single 1 m) (hx.taylor y)) * ρ ^ m with hb
  have hT : ∀ y n, coeff n (Θ y) = ∑ m ∈ Finset.range (n + 1), b y m * coeff n (α ^ m) := by
    intro y n
    rw [coeff_eq_sum_taylor hx θ Θ hΘ0 hΘt y n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hτ, hτα, mul_pow, ← map_pow, coeff_C_mul, hb, mul_assoc]
  -- (**): `|b_m(y)| < |θ(y)|` for `y ≠ 0` and `m ≥ 1`.
  have hstar : ∀ y ≠ 0, ∀ m, 1 ≤ m → v (b y m) < v (θ y) := by
    intro y hy m hm
    obtain ⟨δ, hδ, hcoeff⟩ := hE3 y hy
    refine lt_of_le_of_lt ?_ hδ
    refine valuation_le_of_coeff_sum v hq hαlow hαq hαint (b y) δ (fun n hn => ?_) m hm
    rw [← hT]
    exact hcoeff n hn
  -- Step 3: the second flag vector `F₂ = ∑_m β_m α^m`.
  set F₂ := C A₂₁ * τ + C A₂₂ * (Θ h₂ - C (θ h₂)) with hF₂
  set β : ℕ → Ω := fun m => A₂₂ * b h₂ m + if m = 1 then A₂₁ * ρ else 0 with hβ
  have hF₂sum : ∀ n, 1 ≤ n → coeff n F₂ = ∑ m ∈ Finset.range (n + 1), β m * coeff n (α ^ m) := by
    intro n hn
    have hτn : coeff n τ = ρ * coeff n α := by
      rw [hα, coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hρ0, one_mul]
    rw [hF₂, map_add, coeff_C_mul, coeff_C_mul, hτn, map_sub (coeff n) (Θ h₂), coeff_C,
      ite_eq_right (by omega : n ≠ 0), sub_zero, hT h₂ n]
    simp only [hβ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 1, ite_eq_left (Finset.mem_range.2 (by omega)),
      pow_one]
    ring
  set t : ℕ → Ω := fun n => nu * (if n = 2 * q then 1 else 0) + mu * e n with ht
  have hF2' : ∀ n, v (coeff n F₂ - t n) < 1 := fun n => hF2 n
  have ht_le : ∀ n, v (t n) ≤ 1 := by
    intro n
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hnu, one_mul]; split_ifs <;> simp
    · rw [map_mul]; exact mul_le_one' hmu (he_le n)
  have hβint : ∀ m, 1 ≤ m → v (β m) ≤ 1 := by
    refine valuation_le_of_coeff_sum v hq hαlow hαq hαint β 1 fun n hn => ?_
    rw [← hF₂sum n hn]
    exact valuation_le_one_of_sub_lt v (hF2' n) (ht_le n)
  -- The coefficient of `F₂` at `U^(Dq)` is close to `∑_m β_m G(D, m)`.
  set G : ℕ → ℕ → Ω := fun D m => if m = D then 1 else if m + (p - 1) = D then (m : Ω) * c else 0
    with hG
  have happrox : ∀ D, 1 ≤ D → D ≤ p + 1 →
      v (coeff (D * q) F₂ - ∑ m ∈ Finset.range (D * q + 1), β m * G D m) < 1 := by
    intro D hD1 hD
    rw [hF₂sum _ (Nat.mul_pos hD1 hq), ← Finset.sum_sub_distrib]
    refine v.map_sum_lt one_ne_zero fun m _ => ?_
    rw [← mul_sub]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hG0 : G D 0 = 0 := by
        simp only [hG, Nat.cast_zero, zero_mul]
        split_ifs <;> first | (exfalso; omega) | rfl
      rw [hG0, pow_zero, coeff_one, ite_eq_right (Nat.mul_pos hD1 hq).ne', sub_zero, mul_zero, map_zero]
      exact one_pos
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hβint m hm)).trans_lt
        (valuation_coeff_pow_sub_lt v hp3 hq hc.le hαint hαclose hD hm)
  -- Four coefficient comparisons.
  have hclose : ∀ {a b' d : Ω}, v (a - b') < 1 → v (a - d) < 1 → v (b' - d) < 1 :=
    @fun a b' d h h' => by
      have : b' - d = (a - d) - (a - b') := by ring
      rw [this]; exact v.map_sub_lt h' h
  have hp1 : (1 : ℕ) ≠ p := by omega
  have hmem : ∀ {D m : ℕ}, 1 ≤ D → m ≤ D → m ∈ Finset.range (D * q + 1) := @fun D m _ hm =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans hm (Nat.le_mul_of_pos_right D hq)))
  -- `D = 1`: `β_1 ≈ μ`.
  have hS1 : ∑ m ∈ Finset.range (1 * q + 1), β m * G 1 m = β 1 := by
    rw [Finset.sum_eq_single 1 (fun m _ hm => ?_) (fun h => absurd (hmem le_rfl le_rfl) h)]
    · simp [hG]
    · simp only [hG, ite_eq_right hm]
      rw [ite_eq_right (by omega), mul_zero]
  have hβ1 : v (β 1 - mu) < 1 := by
    have h := happrox 1 le_rfl (by omega)
    rw [hS1, one_mul] at h
    have h' := hF2' q
    have et : t q = mu := by
      simp only [ht, he, hq2, hqp, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    rw [et] at h'
    exact hclose h h'
  -- `D = 2`: `β_2 ≈ ν`.
  have hS2 : ∑ m ∈ Finset.range (2 * q + 1), β m * G 2 m = β 2 := by
    rw [Finset.sum_eq_single 2 (fun m _ hm => ?_) (fun h => absurd (hmem (by omega) le_rfl) h)]
    · simp [hG]
    · simp only [hG, ite_eq_right hm]
      split_ifs with h
      · have : m = 0 := by omega
        subst this
        simp
      · rw [mul_zero]
  have hβ2 : v (β 2 - nu) < 1 := by
    have h := happrox 2 (by omega) (by omega)
    rw [hS2] at h
    have h' := hF2' (2 * q)
    have et : t (2 * q) = nu := by
      simp only [ht, he, h2q, h2p, ↓reduceIte, mul_zero, mul_one, add_zero]
    rw [et] at h'
    exact hclose h h'
  -- `D = p`: `β_p + c β_1 ≈ μ c`, so `|β_p| < 1`.
  have hSp : ∑ m ∈ Finset.range (p * q + 1), β m * G p m = β 1 * c + β p := by
    rw [Finset.sum_eq_add 1 p hp1 (fun m _ hm => ?_) (fun h => absurd (hmem (by omega) (by omega)) h)
      (fun h => absurd (hmem (by omega) le_rfl) h)]
    · simp only [hG, ite_eq_right hp1, ite_eq_left (show 1 + (p - 1) = p by omega), ite_eq_left rfl, Nat.cast_one,
        one_mul, mul_one]
    · simp only [hG, ite_eq_right hm.2]
      rw [ite_eq_right (by omega), mul_zero]
  have hβp : v (β p) < 1 := by
    have h := happrox p (by omega) (by omega)
    rw [hSp] at h
    have h' := hF2' (p * q)
    have et : t (p * q) = mu * c := by
      simp only [ht, he, hp2, hpq, ↓reduceIte, mul_zero, mul_one, zero_add]
    rw [et] at h'
    have hβc : v ((mu - β 1) * c) < 1 := by
      rw [map_mul, hc, mul_one, v.map_sub_swap]; exact hβ1
    have hid : β p = -(coeff (p * q) F₂ - (β 1 * c + β p)) + (coeff (p * q) F₂ - mu * c)
        + (mu - β 1) * c := by ring
    rw [hid]
    refine v.map_add_lt (v.map_add_lt (by rw [Valuation.map_neg]; exact h) h') hβc
  -- `D = p + 1`: `β_(p+1) + 2 c β_2 ≈ 0`, so `|β_(p+1)| = 1`.
  have hSp1 : ∑ m ∈ Finset.range ((p + 1) * q + 1), β m * G (p + 1) m = β 2 * (2 * c) + β (p + 1) := by
    rw [Finset.sum_eq_add 2 (p + 1) (by omega) (fun m _ hm => ?_)
      (fun h => absurd (hmem (by omega) (by omega)) h) (fun h => absurd (hmem (by omega) le_rfl) h)]
    · simp only [hG, ite_eq_right (show (2 : ℕ) ≠ p + 1 by omega),
        ite_eq_left (show 2 + (p - 1) = p + 1 by omega), ite_eq_left rfl, mul_one]
      norm_num
    · simp only [hG, ite_eq_right hm.2]
      rw [ite_eq_right (by omega), mul_zero]
  have hβp1 : v (β (p + 1)) = 1 := by
    have h := happrox (p + 1) (by omega) le_rfl
    rw [hSp1] at h
    have h' := hF2' ((p + 1) * q)
    have et : t ((p + 1) * q) = 0 := by
      simp only [ht, he, hs2, hs1, hsp, ↓reduceIte, mul_zero, add_zero]
    rw [et, sub_zero] at h'
    have h2c : v (-(2 * c * nu)) = 1 := by
      rw [Valuation.map_neg, map_mul, map_mul, valuation_two v hp3, hc, hnu, one_mul, one_mul]
    rw [← h2c]
    refine v.map_eq_of_sub_lt ?_
    rw [h2c]
    have hid : β (p + 1) - -(2 * c * nu) = -(coeff ((p + 1) * q) F₂ - (β 2 * (2 * c) + β (p + 1)))
        + coeff ((p + 1) * q) F₂ - (β 2 - nu) * (2 * c) := by ring
    rw [hid]
    refine v.map_sub_lt (v.map_add_lt (by rw [Valuation.map_neg]; exact h) h') ?_
    rw [map_mul, map_mul, valuation_two v hp3, hc, mul_one, mul_one]
    exact hβ2
  -- Step 4: the chain `D^[1] D^[p] h₂ = D^[p+1] h₂` and (**) at `m = 1`.
  set g := MvPowerSeries.coeff (Finsupp.single 1 p) (hx.taylor h₂) with hg
  have hD1 : MvPowerSeries.coeff (Finsupp.single 1 1) (hx.taylor g) =
      MvPowerSeries.coeff (Finsupp.single 1 (p + 1)) (hx.taylor h₂) := by
    rw [hg, hx.coeff_taylor_coeff_taylor, Fin.prod_univ_two, Finsupp.single_add]
    simp only [Finsupp.single_eq_same, Nat.cast_one, Nat.choose_succ_self_right, Nat.cast_add,
      CharP.cast_eq_zero, zero_add]
    simp
  have hβp1' : β (p + 1) = A₂₂ * ρ ^ p * (θ (MvPowerSeries.coeff (Finsupp.single 1 1)
      (hx.taylor g)) * ρ) := by
    rw [hD1]
    simp only [hβ, hb, ite_eq_right (show p + 1 ≠ 1 by omega), add_zero]
    ring
  have hβp' : β p = A₂₂ * ρ ^ p * θ g := by
    simp only [hβ, hb, ite_eq_right hp1.symm, add_zero, ← hg]
    ring
  by_cases hg0 : g = 0
  · rw [hβp1', hg0, map_zero, map_zero, map_zero, zero_mul, mul_zero, map_zero] at hβp1
    exact zero_ne_one hβp1
  · have h1 := hstar g hg0 1 le_rfl
    simp only [hb, pow_one] at h1
    have hK : 0 < v (A₂₂ * ρ ^ p) := by
      rcases (zero_le : (0:ℝ≥0) ≤ v (A₂₂ * ρ ^ p)).lt_or_eq with h | h
      · exact h
      · rw [hβp1', map_mul, ← h, zero_mul] at hβp1
        exact absurd hβp1 zero_ne_one
    have hlt : v (β (p + 1)) < v (β p) := by
      rw [hβp1', hβp', Valuation.map_mul v (A₂₂ * ρ ^ p), Valuation.map_mul v (A₂₂ * ρ ^ p)]
      exact mul_lt_mul_of_pos_left h1 hK
    rw [hβp1] at hlt
    exact absurd (hlt.trans hβp) (lt_irrefl 1)

end Flag

end Singularity.Model.Frame
