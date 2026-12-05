/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AttainmentPartner
import Singularity.Valuation.T5FrameClassification

/-!
# The step criterion for (DEG-p) and its three failure modes, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the algebraic and combinatorial parts of Section 9.75 of the handbook (Volume 9), "The step criterion for (DEG-p) and its three failure modes".

The frames are the abstract frames of `Singularity.T5FrameSuprema`: `ν : AddValuation Ω (WithTop ℝ)` is an additive valuation, `IsFrame ν B L W lam` is a frame `(B, L, W)` with `λ = dist(W, B)`, `asClass p L g` is the class `[g]_L`, and `frameSupSet ν p B L g` has the least upper bound `D_B(g)`. The weights `w_i(F)`, the least weight `μ_F` and the dominant set `M(F)` are `weight`, `minWeight` and `dominantSet` of `Singularity.T5DominantCounterexample`.

## Main definitions

* `valueGroup ν L`: the value group `Γ` of `L`, as a subgroup of `ℝ`.
* `ord Γ λ`: the order of `λ + Γ` in `ℝ / Γ`. The value `0` stands for the infinite order, so `ord Γ λ = 0` exactly when `λ ∉ ℚΓ` (`ord_eq_zero_iff`).
* `IsTCoordIn`: the class `[g]_L` contains a t-coordinate of `L` over `B`.
* `IsPolyMaximizer`, `PAll`: a polynomial maximizer of `[g]_L` with `μ_F = D`, and the condition (P-all) of the Setting of Section 9.68.
* `CStep`, `CStepSome`: the condition (C-step) of Theorem 9.75.2, with "every polynomial maximizer" and with "some polynomial maximizer".
* `FailU`, `FailZero`, `FailP`: the three failure modes (F-u), (F-0) and (F-P) of Theorem 9.75.8.
* `IsDegPRep`, `HasDegPRep`: a representative `a + v W' + η ^ p W' ^ p` of degree `p` form of `[g]_L` in a frame `(B, L, W')`.

## Main results

* **Proposition 9.75.4, parts 2 to 5, as arithmetic.** `ord_dvd_sub_one` (part 2), `eq_zero_of_dvd_pow_sub_one` (Exercise 3), `eq_zero_of_ord` (part 3), `natCast_mul_not_mem_of_ord_eq_zero`, `eq_of_ord_eq_zero` and `sub_not_mem_of_ord_eq_zero` (part 4 (a), (b) and (f)), and `exists_ord_eq_pow` (part 5).
* **Proposition 9.75.4 in a frame.** `mem_valueGroup_of_mem_dominantSet` (part 1): each `j ∈ M(F)` is a power of `p`, and `D - jλ ∈ Γ`. `eq_one_of_mem_dominantSet` (part 3): if `p ∣ ord(λ)` and `D - λ ∈ Γ`, then `M(F) = {1}`. `minWeight_ne_zero_of_ord_eq_zero` and `eq_of_mem_dominantSet_of_ord_eq_zero` (part 4 (a) and (b)). `exists_ord_eq_pow_of_minWeight_eq_zero` (part 5).
* **Lemma 9.75.5 and Corollary 9.75.6.** `pow_mul_sub_eq_sum` (Exercise 8), `pow_mul_sub_mem` (part 3), `exists_isFrame_tower` and `exists_isFrame_tower_of_cStep` (parts 1 and 3), and `rational_of_rational`, `dyadic_of_dyadic`, `mem_of_nsmul_mem` and `mem_of_mem` (Corollary 9.75.6, parts 1 to 4).
* **Theorem 9.75.2.** `isTCoordIn_iff_cStep`, `cStep_iff_cStepSome` and `cStep_iff_of_isFrame`: the class contains a t-coordinate if and only if (C-step) holds, "every" can be replaced by "some", and (C-step) does not depend on the coordinate.
* **Theorem 9.75.3.** `hasDegPRep_iff`, `not_bal_of_cStep`, `bal_of_not_cStep`, `hasDegPRep_iff_bal_of_not_cStep` and `cStep_iff_hasDegPRep_and_not_bal`: parts 1 to 4. `isDegPRep_of_isFrame` proves that a t-coordinate `V` is the representative `0 + 1 · V + 0 · V ^ p`.
* **Theorem 9.75.8.** `not_cStep_iff`: (C-step) fails if and only if (F-u), (F-0) or (F-P) holds. `not_failU_and_failZero`, `not_failU_and_failP` and `not_failZero_and_failP`: the three modes exclude each other. `not_hasDegPRep_of_failU` (item 1) and `failZero_of_coset`, `failP_of_coset` (item 4).

## The named statements

Each deep step is a definition of a proposition, not an axiom, and it is a hypothesis of the results that use it. Each docstring names the result of the handbook.

* `TCoordinateValues`: Proposition 9.42.1, part 1. A t-coordinate `V` in the class has `dist(V, B) = D_B(g)`, and `D_B(g)` is attained. `tCoordinateValues_of_neg` proves it when `dist(V, B) < 0`, from Proposition P4.2, part 3 (`isLUB_frameSup_of_isFrame`).
* `CosetIndependence`: Lemma 9.40.5. The coset `λ + Γ` does not depend on the t-coordinate.
* `TieData`: Steps 0 and 1 of the proof of Theorem 9.68.1, for each polynomial maximizer of a class with a t-coordinate. Steps 2 to 4 are `tie_of_comparison`.
* `PartnerOfTie`: Corollary 9.68.2, from 3 to 1. At `D < 0` attained, a polynomial maximizer with (P-all) gives a t-coordinate.
* `PartnerAtZero`: Corollary 9.52.5. At `D = 0` attained with `λ ∈ Γ`, the class contains a t-coordinate.
* `ExistsMaximizer`: Proposition 9.32.3, part 1. An attained frame supremum has a polynomial maximizer.
* `ExactSplit`: Theorem 9.70.7 with Proposition 9.68.6, consequence (c). A representative of degree `p` form satisfies (BAL) if and only if the class contains no t-coordinate. The condition (BAL) is an abstract predicate `bal`.
* `AttainedOfDegPRep`: Proposition 9.75.7. A representative of degree `p` form forces attainment.
* `NextFrame`: the step of the proof of Lemma 9.75.5. (C-step) at the step gives a frame `(B, L_{j+1}, θ'_j)` with `p dist(θ'_j, B) = D_j` (Theorem 9.75.2, Proposition 9.42.1, Proposition 9.59.20, parts 2 and 3, and Lemma 9.75.1, part 3).

The bound `D ≤ 0` of Lemma 9.75.1, part 1 (Proposition 9.32.3, part 2), is a hypothesis.

## What is not proved

* Target T5 is not proved. No (C-step) at a step of a tower is proved, and Question 9.75.19 is open.
* The named statements above are not proved here.
* Lemma 9.75.1, Corollary 9.75.9, Remark 9.75.10, Lemma 9.75.11 (the Shadow Lemma), Corollary 9.75.12, Remarks 9.75.13 and 9.75.14 and Propositions 9.75.15 to 9.75.17 are not formalized.
* Theorem 9.75.18 is in `Singularity.T5SeparableCellTwo`, in the form with Question 9.59.26 (`algebraicTypeTerminationClassOTauOne_of_degP`).

## References

* The handbook, Volume 9, Section 9.75 (Theorems 9.75.2, 9.75.3 and 9.75.8, Proposition 9.75.4, Lemma 9.75.5, Corollary 9.75.6, Proposition 9.75.7 and Exercises 3 and 8), and the results it cites: Proposition 9.32.3, Lemma 9.40.5, Proposition 9.42.1, Corollary 9.52.5, Theorem 9.68.1, Corollary 9.68.2, Proposition 9.68.6 and Theorem 9.70.7.
* The degp research notes and the referee report on them.
* The plan of Target T5 (issue #678).
-/

open Polynomial

namespace Singularity

namespace T5StepCriterion

open T5FrameSuprema T5DominantCounterexample T5AttainmentPartner T5FrameClassification

/-! ### The value group -/

section ValueGroup

variable {Ω : Type*} [Field Ω]

/-- **The value group** `Γ` of `L`: the real numbers `ν(y)` with `y ∈ L`, `y ≠ 0`. A real value excludes `y = 0`, since `ν(0) = ⊤`. -/
def valueGroup (ν : AddValuation Ω (WithTop ℝ)) (L : Subfield Ω) : AddSubgroup ℝ where
  carrier := {γ | ∃ y ∈ L, ν y = (γ : WithTop ℝ)}
  add_mem' := by
    rintro a b ⟨y, hy, hya⟩ ⟨z, hz, hzb⟩
    exact ⟨y * z, mul_mem hy hz, by rw [AddValuation.map_mul, hya, hzb, WithTop.coe_add]⟩
  zero_mem' := ⟨1, one_mem L, by rw [AddValuation.map_one, WithTop.coe_zero]⟩
  neg_mem' := by
    rintro a ⟨y, hy, hya⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hya
      exact WithTop.top_ne_coe hya
    refine ⟨y⁻¹, inv_mem hy, ?_⟩
    have h := AddValuation.map_mul ν y⁻¹ y
    rw [inv_mul_cancel₀ hy0, AddValuation.map_one, hya] at h
    have hne : ν y⁻¹ ≠ ⊤ := by
      intro ht
      rw [ht, WithTop.top_add] at h
      exact WithTop.coe_ne_top h
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hr, ← WithTop.coe_add] at h
    have h0 : r + a = 0 := (WithTop.coe_eq_zero.1 h.symm)
    rw [← hr]
    exact WithTop.coe_inj.2 (by linarith)

theorem mem_valueGroup {ν : AddValuation Ω (WithTop ℝ)} {L : Subfield Ω} {γ : ℝ} :
    γ ∈ valueGroup ν L ↔ ∃ y ∈ L, ν y = (γ : WithTop ℝ) :=
  Iff.rfl

end ValueGroup

/-! ### The order of a coset and the index arithmetic -/

section Index

variable (Γ : AddSubgroup ℝ)

/-- **The order** `ord(λ)` of `λ + Γ` in `ℝ / Γ` (the Setting of Section 9.75 of the handbook). The value `0` stands for the infinite order. -/
noncomputable def ord (lam : ℝ) : ℕ :=
  addOrderOf (lam : ℝ ⧸ Γ)

variable {Γ}

theorem natCast_mul_mem {n : ℕ} {x : ℝ} (hx : x ∈ Γ) : (n : ℝ) * x ∈ Γ := by
  rw [← nsmul_eq_mul]
  exact AddSubgroup.nsmul_mem Γ hx n

theorem pow_mul_mem (p j : ℕ) {x : ℝ} (hx : x ∈ Γ) : (p : ℝ) ^ j * x ∈ Γ := by
  rw [← Nat.cast_pow]
  exact natCast_mul_mem hx

/-- `n λ ∈ Γ` if and only if `ord(λ)` divides `n`. -/
theorem natCast_mul_mem_iff_ord_dvd {lam : ℝ} {n : ℕ} : (n : ℝ) * lam ∈ Γ ↔ ord Γ lam ∣ n := by
  rw [ord, addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_zero_iff, nsmul_eq_mul]

/-- `ord(λ) = 1` exactly when `λ ∈ Γ`. -/
theorem ord_eq_one_iff {lam : ℝ} : ord Γ lam = 1 ↔ lam ∈ Γ := by
  have h := natCast_mul_mem_iff_ord_dvd (Γ := Γ) (lam := lam) (n := 1)
  rw [Nat.cast_one, one_mul, Nat.dvd_one] at h
  exact h.symm

/-- `ord(λ) = ∞` (the value `0`) exactly when `λ ∉ ℚΓ`: no `n ≥ 1` has `n λ ∈ Γ`. -/
theorem ord_eq_zero_iff {lam : ℝ} : ord Γ lam = 0 ↔ ∀ n : ℕ, 0 < n → (n : ℝ) * lam ∉ Γ := by
  constructor
  · intro h n hn hmem
    have := natCast_mul_mem_iff_ord_dvd.1 hmem
    rw [h, zero_dvd_iff] at this
    omega
  · intro h
    by_contra h0
    exact h _ (Nat.pos_of_ne_zero h0) (natCast_mul_mem_iff_ord_dvd.2 dvd_rfl)

/-- **Proposition 9.75.4, part 2.** If `D - λ ∈ Γ` and `D - jλ ∈ Γ` with `j ≥ 1`, then `ord(λ)` divides `j - 1`. -/
theorem ord_dvd_sub_one {D lam : ℝ} {j : ℕ} (hj : 1 ≤ j) (h1 : D - lam ∈ Γ)
    (hjm : D - (j : ℝ) * lam ∈ Γ) : ord Γ lam ∣ j - 1 := by
  rw [← natCast_mul_mem_iff_ord_dvd]
  have : ((j - 1 : ℕ) : ℝ) * lam = (D - lam) - (D - (j : ℝ) * lam) := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [this]
  exact sub_mem h1 hjm

/-- **Exercise 3 of Section 9.75.** If `p` is prime, `p ∣ n` and `n ∣ p ^ s - 1`, then `s = 0`. The case `n = 0` (the infinite order) is included. -/
theorem eq_zero_of_dvd_pow_sub_one {p n s : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hn : n ∣ p ^ s - 1) : s = 0 := by
  by_contra hs
  have h1 : p ∣ p ^ s := dvd_pow_self p hs
  have h2 : p ∣ p ^ s - 1 := hpn.trans hn
  have h3 : p ∣ (p ^ s - 1) + 1 := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow s p hp.pos)]
    exact h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 h3))

/-- **Proposition 9.75.4, part 3, the arithmetic.** Let `ord(λ) = ∞` or `p ∣ ord(λ)`. If `D - λ ∈ Γ` and `D - p ^ s λ ∈ Γ`, then `s = 0`. -/
theorem eq_zero_of_ord {p s : ℕ} (hp : p.Prime) {D lam : ℝ} (hord : p ∣ ord Γ lam)
    (h1 : D - lam ∈ Γ) (hs : D - ((p ^ s : ℕ) : ℝ) * lam ∈ Γ) : s = 0 :=
  eq_zero_of_dvd_pow_sub_one hp hord (ord_dvd_sub_one (Nat.one_le_pow _ _ hp.pos) h1 hs)

/-- **Proposition 9.75.4, part 4 (a), the arithmetic.** If `λ ∉ ℚΓ`, then `jλ ∉ Γ` for `j ≥ 1`. -/
theorem natCast_mul_not_mem_of_ord_eq_zero {lam : ℝ} (h : ord Γ lam = 0) {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) * lam ∉ Γ :=
  ord_eq_zero_iff.1 h j hj

theorem lt_false_of_ord_eq_zero {D lam : ℝ} (h : ord Γ lam = 0) {j j' : ℕ} (hjj : j < j')
    (hj : D - (j : ℝ) * lam ∈ Γ) (hj' : D - (j' : ℝ) * lam ∈ Γ) : False := by
  refine natCast_mul_not_mem_of_ord_eq_zero h (j := j' - j) (by omega) ?_
  have : ((j' - j : ℕ) : ℝ) * lam = (D - (j : ℝ) * lam) - (D - (j' : ℝ) * lam) := by
    rw [Nat.cast_sub hjj.le]
    ring
  rw [this]
  exact sub_mem hj hj'

/-- **Proposition 9.75.4, part 4 (b), the arithmetic.** If `λ ∉ ℚΓ`, then at most one `j` has `D - jλ ∈ Γ`. -/
theorem eq_of_ord_eq_zero {D lam : ℝ} (h : ord Γ lam = 0) {j j' : ℕ}
    (hj : D - (j : ℝ) * lam ∈ Γ) (hj' : D - (j' : ℝ) * lam ∈ Γ) : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (lt_false_of_ord_eq_zero h hlt hj hj').elim
  · exact heq
  · exact (lt_false_of_ord_eq_zero h hgt hj' hj).elim

/-- **Proposition 9.75.4, part 4 (f), the arithmetic.** If `λ ∉ ℚΓ` and `p ≥ 2`, then `D ∈ pλ + Γ` and `D ∈ λ + Γ` do not both hold. -/
theorem sub_not_mem_of_ord_eq_zero {p : ℕ} (hp : 2 ≤ p) {D lam : ℝ} (h : ord Γ lam = 0)
    (hpD : D - (p : ℝ) * lam ∈ Γ) : D - lam ∉ Γ := by
  intro h1
  have h1' : D - ((1 : ℕ) : ℝ) * lam ∈ Γ := by rwa [Nat.cast_one, one_mul]
  have := eq_of_ord_eq_zero h hpD h1'
  omega

/-- **Proposition 9.75.4, part 5, the arithmetic.** If `p ^ s λ ∈ Γ`, then `ord(λ)` is a power of `p`. -/
theorem exists_ord_eq_pow {p s : ℕ} (hp : p.Prime) {lam : ℝ} (h : ((p ^ s : ℕ) : ℝ) * lam ∈ Γ) :
    ∃ r ≤ s, ord Γ lam = p ^ r :=
  (Nat.dvd_prime_pow hp).1 (natCast_mul_mem_iff_ord_dvd.1 h)

end Index

/-! ### Lemma 9.75.5 and Corollary 9.75.6: the coset up the tower -/

section Coset

variable {Γ : AddSubgroup ℝ}

/-- **Exercise 8 of Section 9.75.** `p ^ i λ_i - λ_0 = ∑_{j < i} p ^ j (p λ_{j+1} - λ_j)`. -/
theorem pow_mul_sub_eq_sum (p : ℕ) (lam : ℕ → ℝ) (i : ℕ) :
    (p : ℝ) ^ i * lam i - lam 0 =
      ∑ j ∈ Finset.range i, (p : ℝ) ^ j * ((p : ℝ) * lam (j + 1) - lam j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

/-- **Lemma 9.75.5, part 3, the second claim.** If `p λ_{j+1} ≡ λ_j (mod Γ)` for `j < i`, then `p ^ i λ_i ≡ λ_0 (mod Γ)`. -/
theorem pow_mul_sub_mem (p : ℕ) {lam : ℕ → ℝ} {i : ℕ}
    (h : ∀ j < i, (p : ℝ) * lam (j + 1) - lam j ∈ Γ) : (p : ℝ) ^ i * lam i - lam 0 ∈ Γ := by
  rw [pow_mul_sub_eq_sum]
  exact AddSubgroup.sum_mem Γ fun j hj => pow_mul_mem p j (h j (Finset.mem_range.1 hj))

/-- **Corollary 9.75.6, part 1, the arithmetic.** If `p ^ i λ_i ≡ λ_0 (mod Γ)` and `λ_0 ∉ ℚΓ`, then `λ_i ∉ ℚΓ`. -/
theorem rational_of_rational (p i : ℕ) {lam₀ lamᵢ : ℝ} (h : (p : ℝ) ^ i * lamᵢ - lam₀ ∈ Γ)
    {n : ℕ} (hn : (n : ℝ) * lamᵢ ∈ Γ) : (n : ℝ) * lam₀ ∈ Γ := by
  have h1 : (n : ℝ) * lam₀ = (p : ℝ) ^ i * ((n : ℝ) * lamᵢ) - (n : ℝ) * ((p : ℝ) ^ i * lamᵢ - lam₀) := by
    ring
  rw [h1]
  exact sub_mem (pow_mul_mem p i hn) (natCast_mul_mem h)

/-- **Corollary 9.75.6, part 1.** If `λ_0 ∉ ℚΓ`, then `λ_i ∉ ℚΓ`. -/
theorem ord_eq_zero_of_ord_eq_zero (p i : ℕ) {lam₀ lamᵢ : ℝ} (h : (p : ℝ) ^ i * lamᵢ - lam₀ ∈ Γ)
    (h₀ : ord Γ lam₀ = 0) : ord Γ lamᵢ = 0 :=
  ord_eq_zero_iff.2 fun n hn hmem => ord_eq_zero_iff.1 h₀ n hn (rational_of_rational p i h hmem)

/-- **Corollary 9.75.6, part 2.** If `p ^ s λ_i ∈ Γ`, then `p ^ s λ_0 ∈ Γ`. So `λ_0 ∉ ℤ[1/p]Γ` gives `λ_i ∉ ℤ[1/p]Γ`. -/
theorem dyadic_of_dyadic (p i : ℕ) {lam₀ lamᵢ : ℝ} (h : (p : ℝ) ^ i * lamᵢ - lam₀ ∈ Γ) {s : ℕ}
    (hs : (p : ℝ) ^ s * lamᵢ ∈ Γ) : (p : ℝ) ^ s * lam₀ ∈ Γ := by
  have h1 : (p : ℝ) ^ s * lam₀ = (p : ℝ) ^ i * ((p : ℝ) ^ s * lamᵢ) - (p : ℝ) ^ s * ((p : ℝ) ^ i * lamᵢ - lam₀) := by
    ring
  rw [h1]
  exact sub_mem (pow_mul_mem p i hs) (pow_mul_mem p s h)

/-- **Corollary 9.75.6, part 3, the last claim.** If `i ≥ 1` and `p λ_i ∈ Γ`, then `λ_0 ∈ Γ`. -/
theorem mem_of_nsmul_mem (p : ℕ) {i : ℕ} (hi : 1 ≤ i) {lam₀ lamᵢ : ℝ}
    (h : (p : ℝ) ^ i * lamᵢ - lam₀ ∈ Γ) (hp : (p : ℝ) * lamᵢ ∈ Γ) : lam₀ ∈ Γ := by
  have h1 : lam₀ = (p : ℝ) ^ (i - 1) * ((p : ℝ) * lamᵢ) - ((p : ℝ) ^ i * lamᵢ - lam₀) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [h1]
  exact sub_mem (pow_mul_mem p _ hp) h

/-- **Corollary 9.75.6, part 4, the last claim.** If `λ_i ∈ Γ`, then `λ_0 ∈ Γ`. -/
theorem mem_of_mem (p i : ℕ) {lam₀ lamᵢ : ℝ} (h : (p : ℝ) ^ i * lamᵢ - lam₀ ∈ Γ)
    (hm : lamᵢ ∈ Γ) : lam₀ ∈ Γ := by
  have h1 : lam₀ = (p : ℝ) ^ i * lamᵢ - ((p : ℝ) ^ i * lamᵢ - lam₀) := by ring
  rw [h1]
  exact sub_mem (pow_mul_mem p i hm) h

end Coset

/-! ### Classes, maximizers and (C-step) -/

section Defs

variable {Ω : Type*} [Field Ω]

/-- **The class contains a t-coordinate** of `L` over `B`: some `V ∈ [g]_L` gives a frame `(B, L, V)`. -/
def IsTCoordIn (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω) : Prop :=
  ∃ V ∈ asClass p L g, ∃ lam' : ℝ, IsFrame ν B L V lam'

/-- **A polynomial maximizer** of `[g]_L` with `μ_F = D` in the frame `(B, L, W)` (Definition 9.32.1 of the handbook): `F ∈ B[X]`, `F(W) ∈ [g]_L` and `μ_F = D`. -/
def IsPolyMaximizer (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (lam : ℝ) (W : Ω) (B L : Subfield Ω)
    (g : Ω) (D : ℝ) (F : Polynomial Ω) : Prop :=
  F ∈ coeffs B ∧ F.eval W ∈ asClass p L g ∧ minWeight ν lam W F = D

/-- **The condition (P-all)** (the Setting of Section 9.68 of the handbook): each `j ∈ M(F)` with `j ≥ 2` has `β_j(F) ∈ pΓ`. -/
def PAll (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (lam : ℝ) (W : Ω) (L : Subfield Ω)
    (F : Polynomial Ω) : Prop :=
  ∀ j ∈ dominantSet ν lam W F, 2 ≤ j → IsNsmulValue ν p L (ν ((hasseDeriv j F).eval W))

/-- **The condition (C-step)** of Theorem 9.75.2 in the frame `(B, L, W)` with `λ = dist(W, B)`: `D = D_B(g)` is finite and attained, `D - λ ∈ Γ`, and, if `D < 0`, every polynomial maximizer satisfies (P-all). -/
def CStep (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (W : Ω) (lam : ℝ) (g : Ω) :
    Prop :=
  ∃ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) ∧ IsAttained ν p B L g D ∧
    D - lam ∈ valueGroup ν L ∧
    (D < 0 → ∀ F, IsPolyMaximizer ν p lam W B L g D F → PAll ν p lam W L F)

/-- **(C-step) with "some polynomial maximizer"** (Theorem 9.75.2). -/
def CStepSome (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (W : Ω) (lam : ℝ)
    (g : Ω) : Prop :=
  ∃ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) ∧ IsAttained ν p B L g D ∧
    D - lam ∈ valueGroup ν L ∧
    (D < 0 → ∃ F, IsPolyMaximizer ν p lam W B L g D F ∧ PAll ν p lam W L F)

/-- **The failure mode (F-u)** of Theorem 9.75.8: `D` is not attained. -/
def FailU (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω) (D : ℝ) : Prop :=
  ¬ IsAttained ν p B L g D

/-- **The failure mode (F-0)** of Theorem 9.75.8: `D = 0` is attained, and `λ ∉ Γ`. -/
def FailZero (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (lam : ℝ) (g : Ω)
    (D : ℝ) : Prop :=
  D = 0 ∧ IsAttained ν p B L g D ∧ lam ∉ valueGroup ν L

/-- **The failure mode (F-P)** of Theorem 9.75.8: `D < 0` is attained, and some polynomial maximizer `F` has `j ∈ M(F)` with `j ≥ 2` and `β_j(F) ∉ pΓ`. -/
def FailP (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (W : Ω) (lam : ℝ) (g : Ω)
    (D : ℝ) : Prop :=
  D < 0 ∧ IsAttained ν p B L g D ∧ ∃ F, IsPolyMaximizer ν p lam W B L g D F ∧
    ∃ j ∈ dominantSet ν lam W F, 2 ≤ j ∧ ¬ IsNsmulValue ν p L (ν ((hasseDeriv j F).eval W))

/-- **A representative of degree `p` form** `a + v W' + η ^ p W' ^ p` of `[g]_L` in the frame `(B, L, W')` (Definition 9.35.1 of the handbook), with `a, v, η ^ p ∈ B`. -/
def IsDegPRep (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g W' : Ω) (lam' : ℝ)
    (a v η : Ω) : Prop :=
  IsFrame ν B L W' lam' ∧ a ∈ B ∧ v ∈ B ∧ η ^ p ∈ B ∧ (fPoly p a v η).eval W' ∈ asClass p L g

/-- **The class has a representative of degree `p` form** in some frame `(B, L, W')`: a positive answer to Question 9.70.11 for this class. -/
def HasDegPRep (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω) : Prop :=
  ∃ W' lam' a v η, IsDegPRep ν p B L g W' lam' a v η

end Defs

/-! ### The named statements -/

section Statements

variable {Ω : Type*} [Field Ω]

/-- **Proposition 9.42.1, part 1** (Volume 9 of the handbook). If `V ∈ [g]_L` is a t-coordinate of `L` over `B` with `λ' = dist(V, B)`, then `D_B(g) = λ'`, and it is attained. This is a definition of a proposition, not an axiom. It is proved here for `λ' < 0` (`tCoordinateValues_of_neg`). -/
def TCoordinateValues (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω) : Prop :=
  ∀ V ∈ asClass p L g, ∀ lam' : ℝ, IsFrame ν B L V lam' →
    IsLUB (frameSupSet ν p B L g) (lam' : WithTop ℝ) ∧ IsAttained ν p B L g lam'

/-- **Lemma 9.40.5** (Volume 9 of the handbook). The coset `λ + Γ` is the same for all t-coordinates of `L` over `B`. This is a definition of a proposition, not an axiom. -/
def CosetIndependence (ν : AddValuation Ω (WithTop ℝ)) (B L : Subfield Ω) : Prop :=
  ∀ V W : Ω, ∀ lam' lam : ℝ, IsFrame ν B L V lam' → IsFrame ν B L W lam →
    lam' - lam ∈ valueGroup ν L

/-- **Steps 0 and 1 of the proof of Theorem 9.68.1** (Volume 9 of the handbook). If `[g]_L` contains a t-coordinate and `D < 0`, then each polynomial maximizer `F` with `μ_F = D` has the data `ComparisonData` of `Singularity.T5AttainmentPartner`. Steps 2 to 4 are `tie_of_comparison`. This is a definition of a proposition, not an axiom. -/
def TieData (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (W : Ω) (lam : ℝ)
    (g : Ω) : Prop :=
  IsTCoordIn ν p B L g → ∀ D : ℝ, D < 0 → ∀ F, IsPolyMaximizer ν p lam W B L g D F →
    ComparisonData ν p lam W B D F

/-- **Corollary 9.68.2, from 3 to 1** (Volume 9 of the handbook). Let `D = D_B(g) < 0` be attained. If some polynomial maximizer satisfies (P-all), then `[g]_L` contains a t-coordinate. This is a definition of a proposition, not an axiom. -/
def PartnerOfTie (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (W : Ω) (lam : ℝ)
    (g : Ω) : Prop :=
  ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) → IsAttained ν p B L g D → D < 0 →
    ∀ F, IsPolyMaximizer ν p lam W B L g D F → PAll ν p lam W L F → IsTCoordIn ν p B L g

/-- **Corollary 9.52.5** (Volume 9 of the handbook). If `D_B(g) = 0` is attained and `λ ∈ Γ`, then `[g]_L` contains a t-coordinate. This is a definition of a proposition, not an axiom. -/
def PartnerAtZero (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (lam : ℝ) (g : Ω) :
    Prop :=
  IsLUB (frameSupSet ν p B L g) ((0 : ℝ) : WithTop ℝ) → IsAttained ν p B L g (0 : ℝ) →
    lam ∈ valueGroup ν L → IsTCoordIn ν p B L g

/-- **Proposition 9.32.3, part 1** (Volume 9 of the handbook). If `D = D_B(g)` is finite and attained, then `[g]_L` has a polynomial maximizer. This is a definition of a proposition, not an axiom. -/
def ExistsMaximizer (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (W : Ω) (lam : ℝ)
    (g : Ω) : Prop :=
  ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) → IsAttained ν p B L g D →
    ∃ F, IsPolyMaximizer ν p lam W B L g D F

/-- **Theorem 9.70.7, with Proposition 9.68.6, consequence (c)** (Volume 9 of the handbook). Over an algebraically maximal base, a representative of degree `p` form of the class of a defect step satisfies (BAL) if and only if the class contains no t-coordinate. The condition (BAL) of the Setting of Section 9.70 is the abstract predicate `bal W' a v η`. This is a definition of a proposition, not an axiom. -/
def ExactSplit (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω)
    (bal : Ω → Ω → Ω → Ω → Prop) : Prop :=
  ∀ W' lam' a v η, IsDegPRep ν p B L g W' lam' a v η → (bal W' a v η ↔ ¬ IsTCoordIn ν p B L g)

/-- **Proposition 9.75.7** (Volume 9 of the handbook). Over an algebraically maximal base, if the class of a defect step has a representative of degree `p` form, then `D_B(g)` is attained. This is a definition of a proposition, not an axiom. -/
def AttainedOfDegPRep (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L : Subfield Ω) (g : Ω) : Prop :=
  HasDegPRep ν p B L g → ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) →
    IsAttained ν p B L g D

/-- **The step of the proof of Lemma 9.75.5** (Volume 9 of the handbook). If (C-step) holds for `[g]_L` in a frame `(B, L, W)`, with `D = D_B(g)`, then the next field `L'` of the tower has a frame `(B, L', θ')` with `p dist(θ', B) = D`. The proof in the handbook takes the t-coordinate `V` of Theorem 9.75.2, `θ'` with `℘(θ') = V`, Proposition 9.59.20, parts 2 and 3, and Lemma 9.75.1, part 3. This is a definition of a proposition, not an axiom. -/
def NextFrame (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (B L L' : Subfield Ω) (g : Ω) : Prop :=
  ∀ W lam, IsFrame ν B L W lam → ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) →
    CStep ν p B L W lam g → ∃ W' lam', IsFrame ν B L' W' lam' ∧ (p : ℝ) * lam' = D

end Statements

/-! ### Proposition 9.75.4 in a frame -/

section FrameIndex

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] [IsAlgClosed Ω] {B L : Subfield Ω} {W : Ω} {lam : ℝ}

omit [CharP Ω p] [IsAlgClosed Ω] hp in
/-- The value `β_j(F) = ν(F^[j](W))` of an index `j` of weight `D` lies in `Γ`, and `D - jλ = β_j(F)`. -/
theorem sub_mem_valueGroup_of_weight_eq (hF : IsFrame ν B L W lam) {F : Polynomial Ω}
    (hFB : F ∈ coeffs B) {D : ℝ} {j : ℕ} (hj : weight ν lam W F j = D) :
    D - (j : ℝ) * lam ∈ valueGroup ν L := by
  have hne : ν ((hasseDeriv j F).eval W) ≠ ⊤ := by
    intro ht
    rw [weight, ht, WithTop.top_add] at hj
    exact WithTop.top_ne_coe hj
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [weight, ← hr, ← WithTop.coe_add, WithTop.coe_inj] at hj
  refine ⟨(hasseDeriv j F).eval W,
    eval_mem_of_mem_coeffs (coeffs_mono hF.le (hasseDeriv_mem_coeffs hFB j)) hF.mem, ?_⟩
  rw [← hr]
  exact WithTop.coe_inj.2 (by linarith)

/-- **Proposition 9.75.4, part 1** (Volume 9 of the handbook). Let `F ∈ B[X]` have `μ_F = D`. Each `j ∈ M(F)` is a power of `p`, and `D - jλ = β_j(F) ∈ Γ`. -/
theorem mem_valueGroup_of_mem_dominantSet (hF : IsFrame ν B L W lam) {F : Polynomial Ω}
    (hFB : F ∈ coeffs B) {D : ℝ} (hμ : minWeight ν lam W F = D) {j : ℕ}
    (hj : j ∈ dominantSet ν lam W F) :
    (∃ e : ℕ, j = p ^ e) ∧ D - (j : ℝ) * lam ∈ valueGroup ν L :=
  ⟨mem_dominantSet_eq_pow (p := p) hF hFB hj,
    sub_mem_valueGroup_of_weight_eq hF hFB (hj.2.2.trans hμ)⟩

/-- **Proposition 9.75.4, part 3** (Volume 9 of the handbook). Let `ord(λ) = ∞` or `p ∣ ord(λ)`, let `F ∈ B[X]` have `μ_F = D`, and let `D - λ ∈ Γ`. Then `M(F) = {1}`. -/
theorem eq_one_of_mem_dominantSet (hF : IsFrame ν B L W lam) {F : Polynomial Ω}
    (hFB : F ∈ coeffs B) {D : ℝ} (hμ : minWeight ν lam W F = D)
    (hord : p ∣ ord (valueGroup ν L) lam) (h1 : D - lam ∈ valueGroup ν L) {j : ℕ}
    (hj : j ∈ dominantSet ν lam W F) : j = 1 := by
  obtain ⟨⟨e, rfl⟩, hmem⟩ := mem_valueGroup_of_mem_dominantSet (p := p) hF hFB hμ hj
  rw [eq_zero_of_ord hp.out hord h1 hmem, pow_zero]

omit hp [CharP Ω p] [IsAlgClosed Ω] in
/-- **Proposition 9.75.4, part 4 (a)** (Volume 9 of the handbook). If `λ ∉ ℚΓ`, then no `F ∈ B[X]` has `μ_F = 0`. So the value `D = 0` is not attained by a polynomial maximizer. -/
theorem minWeight_ne_zero_of_ord_eq_zero (hF : IsFrame ν B L W lam)
    (hord : ord (valueGroup ν L) lam = 0) {F : Polynomial Ω} (hFB : F ∈ coeffs B) :
    minWeight ν lam W F ≠ ((0 : ℝ) : WithTop ℝ) := by
  intro h0
  obtain ⟨j, hj1, hj⟩ := exists_weight_eq_minWeight (h0 ▸ WithTop.coe_ne_top :
    minWeight ν lam W F ≠ ⊤)
  have hmem := sub_mem_valueGroup_of_weight_eq hF hFB (hj.trans h0)
  rw [zero_sub] at hmem
  exact natCast_mul_not_mem_of_ord_eq_zero hord hj1 (by simpa using neg_mem hmem)

omit hp [CharP Ω p] [IsAlgClosed Ω] in
/-- **Proposition 9.75.4, part 4 (b)** (Volume 9 of the handbook). If `λ ∉ ℚΓ`, then all the polynomials `F ∈ B[X]` with `μ_F = D` have the same single index: `j ∈ M(F)` and `j' ∈ M(F')` give `j = j'`. -/
theorem eq_of_mem_dominantSet_of_ord_eq_zero (hF : IsFrame ν B L W lam)
    (hord : ord (valueGroup ν L) lam = 0) {F F' : Polynomial Ω} (hFB : F ∈ coeffs B)
    (hF'B : F' ∈ coeffs B) {D : ℝ} (hμ : minWeight ν lam W F = D)
    (hμ' : minWeight ν lam W F' = D) {j j' : ℕ} (hj : j ∈ dominantSet ν lam W F)
    (hj' : j' ∈ dominantSet ν lam W F') : j = j' :=
  eq_of_ord_eq_zero hord (sub_mem_valueGroup_of_weight_eq hF hFB (hj.2.2.trans hμ))
    (sub_mem_valueGroup_of_weight_eq hF hF'B (hj'.2.2.trans hμ'))

/-- **Proposition 9.75.4, part 5** (Volume 9 of the handbook). If some `F ∈ B[X]` has `μ_F = 0`, then `λ ∈ p ^ {-s} Γ` for some `s`, and `ord(λ)` is a power of `p`. -/
theorem exists_ord_eq_pow_of_minWeight_eq_zero (hF : IsFrame ν B L W lam) {F : Polynomial Ω}
    (hFB : F ∈ coeffs B) (h0 : minWeight ν lam W F = ((0 : ℝ) : WithTop ℝ)) :
    ∃ r : ℕ, ord (valueGroup ν L) lam = p ^ r := by
  obtain ⟨j, hj1, hj⟩ := exists_weight_eq_minWeight (h0 ▸ WithTop.coe_ne_top :
    minWeight ν lam W F ≠ ⊤)
  obtain ⟨⟨s, rfl⟩, hmem⟩ := mem_valueGroup_of_mem_dominantSet (p := p) hF hFB h0
    ⟨hj1, h0 ▸ WithTop.coe_ne_top, hj⟩
  rw [zero_sub] at hmem
  obtain ⟨r, -, hr⟩ := exists_ord_eq_pow hp.out (by simpa using neg_mem hmem)
  exact ⟨r, hr⟩

end FrameIndex

/-! ### Lemma 9.75.5 in frames -/

section Tower

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} {Γ : AddSubgroup ℝ}

/-- **Lemma 9.75.5, parts 1 and 3** (Volume 9 of the handbook). Let `(B, L_0, W_0)` be a frame. Assume that for each `j < i` each frame `(B, L_j, W)` gives a frame `(B, L_{j+1}, W')` with `p dist(W', B) ≡ dist(W, B) (mod Γ)`. Then `L_i` has a frame `(B, L_i, W)`, and `p ^ i dist(W, B) ≡ λ_0 (mod Γ)`. -/
theorem exists_isFrame_tower {B : Subfield Ω} {L : ℕ → Subfield Ω} {W₀ : Ω} {lam₀ : ℝ}
    (h0 : IsFrame ν B (L 0) W₀ lam₀) {i : ℕ}
    (hstep : ∀ j < i, ∀ W lam, IsFrame ν B (L j) W lam →
      ∃ W' lam', IsFrame ν B (L (j + 1)) W' lam' ∧ (p : ℝ) * lam' - lam ∈ Γ) :
    ∃ W lam, IsFrame ν B (L i) W lam ∧ (p : ℝ) ^ i * lam - lam₀ ∈ Γ := by
  induction i with
  | zero => exact ⟨W₀, lam₀, h0, by simp⟩
  | succ i ih =>
    obtain ⟨W, lam, hW, hmem⟩ := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    obtain ⟨W', lam', hW', hmem'⟩ := hstep i (Nat.lt_succ_self i) W lam hW
    refine ⟨W', lam', hW', ?_⟩
    have h : (p : ℝ) ^ (i + 1) * lam' - lam₀ =
        (p : ℝ) ^ i * ((p : ℝ) * lam' - lam) + ((p : ℝ) ^ i * lam - lam₀) := by
      ring
    rw [h]
    exact add_mem (pow_mul_mem p i hmem') hmem

/-- **Lemma 9.75.5, parts 1 and 3, from (C-step)** (Volume 9 of the handbook). Let all the fields `L_j` have the value group `Γ`, let `(B, L_0, W_0)` be a frame, and assume (C-step) at the steps `j < i` and the step `NextFrame` of the proof. Then `L_i` has a frame `(B, L_i, W)` with `p ^ i dist(W, B) ≡ λ_0 (mod Γ)`. -/
theorem exists_isFrame_tower_of_cStep {B : Subfield Ω} {L : ℕ → Subfield Ω} {g : ℕ → Ω}
    {W₀ : Ω} {lam₀ : ℝ} (hΓ : ∀ j, valueGroup ν (L j) = Γ) (h0 : IsFrame ν B (L 0) W₀ lam₀)
    {i : ℕ} (hC : ∀ j < i, ∀ W lam, IsFrame ν B (L j) W lam → CStep ν p B (L j) W lam (g j))
    (hN : ∀ j < i, NextFrame ν p B (L j) (L (j + 1)) (g j)) :
    ∃ W lam, IsFrame ν B (L i) W lam ∧ (p : ℝ) ^ i * lam - lam₀ ∈ Γ := by
  refine exists_isFrame_tower h0 fun j hj W lam hW => ?_
  have hc := hC j hj W lam hW
  obtain ⟨D, hD, -, hcos, -⟩ := id hc
  obtain ⟨W', lam', hW', hpl⟩ := hN j hj W lam hW D hD hc
  refine ⟨W', lam', hW', ?_⟩
  rw [hpl, ← hΓ j]
  exact hcos

end Tower

/-! ### Theorem 9.75.2: the step criterion -/

section Criterion

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {B L : Subfield Ω} {W : Ω} {lam : ℝ} {g : Ω}

/-- **Proposition 9.42.1, part 1, for `λ' < 0`.** If `V ∈ [g]_L` gives a frame `(B, L, V)` with `λ' = dist(V, B) < 0`, then `D_B(g) = λ'`, and it is attained. This is Proposition P4.2, part 3 (`isLUB_frameSup_of_isFrame`), moved to the class of `g`. -/
theorem tCoordinateValues_of_neg {V : Ω} (hV : V ∈ asClass p L g) {lam' : ℝ}
    (hF : IsFrame ν B L V lam') (hneg : lam' < 0) :
    IsLUB (frameSupSet ν p B L g) (lam' : WithTop ℝ) ∧ IsAttained ν p B L g lam' := by
  have h := isLUB_frameSup_of_isFrame (p := p) hF hneg
  have hc : asClass p L V = asClass p L g := asClass_eq_of_mem hV
  rw [frameSupSet_congr hc, isAttained_congr hc] at h
  exact h

omit hp [CharP Ω p] in
theorem eq_of_isLUB {D D' : ℝ} (hD : IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ))
    (hD' : IsLUB (frameSupSet ν p B L g) (D' : WithTop ℝ)) : D = D' :=
  WithTop.coe_inj.1 (hD.unique hD')

omit hp [CharP Ω p] in
/-- **Theorem 9.75.2, from right to left, with "some polynomial maximizer"** (Volume 9 of the handbook). If (C-step) holds in the form with some polynomial maximizer, then the class contains a t-coordinate. At `D < 0` this is Corollary 9.68.2, and at `D = 0` it is Corollary 9.52.5. -/
theorem isTCoordIn_of_cStepSome (hle : ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) →
      D ≤ 0) (hPT : PartnerOfTie ν p B L W lam g) (hPZ : PartnerAtZero ν p B L lam g)
    (h : CStepSome ν p B L W lam g) : IsTCoordIn ν p B L g := by
  obtain ⟨D, hD, hA, hcos, hP⟩ := h
  rcases (hle D hD).lt_or_eq with hneg | h0
  · obtain ⟨F, hF, hPa⟩ := hP hneg
    exact hPT D hD hA hneg F hF hPa
  · subst h0
    refine hPZ hD hA ?_
    simpa using neg_mem hcos

omit hp [CharP Ω p] in
/-- (C-step) gives (C-step) with "some polynomial maximizer", by Proposition 9.32.3, part 1. -/
theorem cStepSome_of_cStep (hEM : ExistsMaximizer ν p B L W lam g) (h : CStep ν p B L W lam g) :
    CStepSome ν p B L W lam g := by
  obtain ⟨D, hD, hA, hcos, hP⟩ := h
  refine ⟨D, hD, hA, hcos, fun hneg => ?_⟩
  obtain ⟨F, hF⟩ := hEM D hD hA
  exact ⟨F, hF, hP hneg F hF⟩

/-- **Theorem 9.75.2, from left to right** (Volume 9 of the handbook). If `[g]_L` contains a t-coordinate, then (C-step) holds. Proposition 9.42.1 gives the attainment and the coset, and Theorem 9.68.1 (`tie_of_comparison` with `TieData`) gives (P-all). -/
theorem cStep_of_isTCoordIn (hW : IsFrame ν B L W lam) (hTV : TCoordinateValues ν p B L g)
    (hCI : CosetIndependence ν B L) (hTD : TieData ν p B L W lam g)
    (h : IsTCoordIn ν p B L g) : CStep ν p B L W lam g := by
  obtain ⟨V, hV, lam', hFV⟩ := h
  obtain ⟨hD, hA⟩ := hTV V hV lam' hFV
  refine ⟨lam', hD, hA, hCI V W lam' lam hFV hW, fun hneg F hF => ?_⟩
  obtain ⟨C, -, hC⟩ := tie_of_comparison hW hneg hF.2.2 (hTD ⟨V, hV, lam', hFV⟩ lam' hneg F hF)
  exact fun j hj hj2 => (hC j hj hj2).2.2.2

/-- **Theorem 9.75.2 (the step criterion)** (Volume 9 of the handbook). Let `(B, L, W)` be a frame with `λ = dist(W, B)`, and let `D_B(g) ≤ 0` whenever it is finite. Then `[g]_L` contains a t-coordinate of `L` over `B` if and only if (C-step) holds. -/
theorem isTCoordIn_iff_cStep (hW : IsFrame ν B L W lam)
    (hle : ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) → D ≤ 0)
    (hTV : TCoordinateValues ν p B L g) (hCI : CosetIndependence ν B L)
    (hTD : TieData ν p B L W lam g) (hPT : PartnerOfTie ν p B L W lam g)
    (hPZ : PartnerAtZero ν p B L lam g) (hEM : ExistsMaximizer ν p B L W lam g) :
    IsTCoordIn ν p B L g ↔ CStep ν p B L W lam g :=
  ⟨cStep_of_isTCoordIn hW hTV hCI hTD,
    fun h => isTCoordIn_of_cStepSome hle hPT hPZ (cStepSome_of_cStep hEM h)⟩

/-- **Theorem 9.75.2, "every" and "some"** (Volume 9 of the handbook). In (C-step), "every polynomial maximizer" can be replaced by "some polynomial maximizer". -/
theorem cStep_iff_cStepSome (hW : IsFrame ν B L W lam)
    (hle : ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) → D ≤ 0)
    (hTV : TCoordinateValues ν p B L g) (hCI : CosetIndependence ν B L)
    (hTD : TieData ν p B L W lam g) (hPT : PartnerOfTie ν p B L W lam g)
    (hPZ : PartnerAtZero ν p B L lam g) (hEM : ExistsMaximizer ν p B L W lam g) :
    CStep ν p B L W lam g ↔ CStepSome ν p B L W lam g :=
  ⟨cStepSome_of_cStep hEM,
    fun h => cStep_of_isTCoordIn hW hTV hCI hTD (isTCoordIn_of_cStepSome hle hPT hPZ h)⟩

/-- **Theorem 9.75.2, the independence of the coordinate** (Volume 9 of the handbook). (C-step) holds in the frame `(B, L, W)` if and only if it holds in the frame `(B, L, W')`, because both are equivalent to "`[g]_L` contains a t-coordinate". -/
theorem cStep_iff_of_isFrame {W' : Ω} {lam' : ℝ} (hW : IsFrame ν B L W lam)
    (hW' : IsFrame ν B L W' lam')
    (hle : ∀ D : ℝ, IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ) → D ≤ 0)
    (hTV : TCoordinateValues ν p B L g) (hCI : CosetIndependence ν B L)
    (hTD : TieData ν p B L W lam g) (hPT : PartnerOfTie ν p B L W lam g)
    (hEM : ExistsMaximizer ν p B L W lam g) (hTD' : TieData ν p B L W' lam' g)
    (hPT' : PartnerOfTie ν p B L W' lam' g) (hEM' : ExistsMaximizer ν p B L W' lam' g)
    (hPZ : PartnerAtZero ν p B L lam g) (hPZ' : PartnerAtZero ν p B L lam' g) :
    CStep ν p B L W lam g ↔ CStep ν p B L W' lam' g :=
  (isTCoordIn_iff_cStep hW hle hTV hCI hTD hPT hPZ hEM).symm.trans
    (isTCoordIn_iff_cStep hW' hle hTV hCI hTD' hPT' hPZ' hEM')

end Criterion

/-! ### Theorem 9.75.3: the exact split -/

section Split

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  {B L : Subfield Ω} {g : Ω}

/-- A t-coordinate `V` of `L` over `B` in `[g]_L` is the representative `0 + 1 · V + 0 · V ^ p` of degree `p` form in the frame `(B, L, V)`. -/
theorem isDegPRep_of_isFrame {V : Ω} (hV : V ∈ asClass p L g) {lam' : ℝ}
    (hF : IsFrame ν B L V lam') : IsDegPRep ν p B L g V lam' 0 1 0 := by
  refine ⟨hF, zero_mem B, one_mem B, by rw [zero_pow hp.out.ne_zero]; exact zero_mem B, ?_⟩
  rw [eval_fPoly]
  simpa [zero_pow hp.out.ne_zero] using hV

/-- A t-coordinate in the class gives a representative of degree `p` form. -/
theorem hasDegPRep_of_isTCoordIn (h : IsTCoordIn ν p B L g) : HasDegPRep ν p B L g := by
  obtain ⟨V, hV, lam', hF⟩ := h
  exact ⟨V, lam', 0, 1, 0, isDegPRep_of_isFrame hV hF⟩

variable {bal : Ω → Ω → Ω → Ω → Prop}

omit hp in
/-- **Theorem 9.75.3, part 2, in terms of t-coordinates.** If the class contains a t-coordinate, then no representative of degree `p` form satisfies (BAL). -/
theorem not_bal_of_isTCoordIn (hS : ExactSplit ν p B L g bal) (h : IsTCoordIn ν p B L g)
    {W' : Ω} {lam' : ℝ} {a v η : Ω} (hr : IsDegPRep ν p B L g W' lam' a v η) : ¬ bal W' a v η :=
  fun hb => (hS W' lam' a v η hr).1 hb h

omit hp in
/-- **Theorem 9.75.3, part 3, in terms of t-coordinates.** If the class contains no t-coordinate, then each representative of degree `p` form satisfies (BAL). -/
theorem bal_of_not_isTCoordIn (hS : ExactSplit ν p B L g bal) (h : ¬ IsTCoordIn ν p B L g)
    {W' : Ω} {lam' : ℝ} {a v η : Ω} (hr : IsDegPRep ν p B L g W' lam' a v η) : bal W' a v η :=
  (hS W' lam' a v η hr).2 h

variable {W : Ω} {lam : ℝ}

/-- **Theorem 9.75.3, part 1** (Volume 9 of the handbook). The class has a representative of degree `p` form if and only if (C-step) holds or some representative of degree `p` form satisfies (BAL). -/
theorem hasDegPRep_iff (hiff : IsTCoordIn ν p B L g ↔ CStep ν p B L W lam g)
    (hS : ExactSplit ν p B L g bal) :
    HasDegPRep ν p B L g ↔
      CStep ν p B L W lam g ∨ ∃ W' lam' a v η, IsDegPRep ν p B L g W' lam' a v η ∧ bal W' a v η := by
  constructor
  · rintro ⟨W', lam', a, v, η, hr⟩
    by_cases h : IsTCoordIn ν p B L g
    · exact Or.inl (hiff.1 h)
    · exact Or.inr ⟨W', lam', a, v, η, hr, bal_of_not_isTCoordIn hS h hr⟩
  · rintro (h | ⟨W', lam', a, v, η, hr, -⟩)
    · exact hasDegPRep_of_isTCoordIn (hiff.2 h)
    · exact ⟨W', lam', a, v, η, hr⟩

omit hp in
/-- **Theorem 9.75.3, part 2** (Volume 9 of the handbook). If (C-step) holds, then no representative of degree `p` form, in any frame `(B, L, W')`, satisfies (BAL). -/
theorem not_bal_of_cStep (hiff : IsTCoordIn ν p B L g ↔ CStep ν p B L W lam g)
    (hS : ExactSplit ν p B L g bal) (h : CStep ν p B L W lam g) {W' : Ω} {lam' : ℝ} {a v η : Ω}
    (hr : IsDegPRep ν p B L g W' lam' a v η) : ¬ bal W' a v η :=
  not_bal_of_isTCoordIn hS (hiff.2 h) hr

omit hp in
/-- **Theorem 9.75.3, part 3** (Volume 9 of the handbook). If (C-step) fails, then each representative of degree `p` form, in any frame `(B, L, W')`, satisfies (BAL). -/
theorem bal_of_not_cStep (hiff : IsTCoordIn ν p B L g ↔ CStep ν p B L W lam g)
    (hS : ExactSplit ν p B L g bal) (h : ¬ CStep ν p B L W lam g) {W' : Ω} {lam' : ℝ}
    {a v η : Ω} (hr : IsDegPRep ν p B L g W' lam' a v η) : bal W' a v η :=
  bal_of_not_isTCoordIn hS (fun h' => h (hiff.1 h')) hr

omit hp in
omit hp in
/-- **Theorem 9.75.3, part 3, the two questions** (Volume 9 of the handbook). If (C-step) fails, then exactly one of Questions 9.70.11 and 9.70.12 has a negative answer for this class. Question 9.70.11 has a negative answer when the class has no representative of degree `p` form, and Question 9.70.12 has a negative answer when some representative satisfies (BAL). Exactly one of these holds if and only if the two are equivalent to "the class has a representative of degree `p` form". -/
theorem hasDegPRep_iff_bal_of_not_cStep (hiff : IsTCoordIn ν p B L g ↔ CStep ν p B L W lam g)
    (hS : ExactSplit ν p B L g bal) (h : ¬ CStep ν p B L W lam g) :
    HasDegPRep ν p B L g ↔ ∃ W' lam' a v η, IsDegPRep ν p B L g W' lam' a v η ∧ bal W' a v η := by
  constructor
  · rintro ⟨W', lam', a, v, η, hr⟩
    exact ⟨W', lam', a, v, η, hr, bal_of_not_cStep hiff hS h hr⟩
  · rintro ⟨W', lam', a, v, η, hr, -⟩
    exact ⟨W', lam', a, v, η, hr⟩

/-- **Theorem 9.75.3, part 4** (Volume 9 of the handbook). (C-step) holds if and only if both Questions 9.70.11 and 9.70.12 have positive answers for this class. -/
theorem cStep_iff_hasDegPRep_and_not_bal (hiff : IsTCoordIn ν p B L g ↔ CStep ν p B L W lam g)
    (hS : ExactSplit ν p B L g bal) :
    CStep ν p B L W lam g ↔ HasDegPRep ν p B L g ∧
      ¬ ∃ W' lam' a v η, IsDegPRep ν p B L g W' lam' a v η ∧ bal W' a v η := by
  constructor
  · intro h
    exact ⟨hasDegPRep_of_isTCoordIn (hiff.2 h),
      fun ⟨_, _, _, _, _, hr, hb⟩ => not_bal_of_cStep hiff hS h hr hb⟩
  · rintro ⟨⟨W', lam', a, v, η, hr⟩, hno⟩
    by_contra h
    exact hno ⟨W', lam', a, v, η, hr, bal_of_not_cStep hiff hS h hr⟩

end Split

/-! ### Theorem 9.75.8: the three failure modes -/

section Failure

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} {B L : Subfield Ω}
  {W : Ω} {lam : ℝ} {g : Ω}

/-- **Theorem 9.75.8, the exclusion of (F-u) and (F-0).** -/
theorem not_failU_and_failZero {D : ℝ} :
    ¬ (FailU ν p B L g D ∧ FailZero ν p B L lam g D) :=
  fun ⟨hu, h0⟩ => hu h0.2.1

/-- **Theorem 9.75.8, the exclusion of (F-u) and (F-P).** -/
theorem not_failU_and_failP {D : ℝ} :
    ¬ (FailU ν p B L g D ∧ FailP ν p B L W lam g D) :=
  fun ⟨hu, hP⟩ => hu hP.2.1

/-- **Theorem 9.75.8, the exclusion of (F-0) and (F-P).** -/
theorem not_failZero_and_failP {D : ℝ} :
    ¬ (FailZero ν p B L lam g D ∧ FailP ν p B L W lam g D) :=
  fun ⟨h0, hP⟩ => (h0.1 ▸ hP.1).false

/-- **Theorem 9.75.8, item 4, at `D = 0`** (Volume 9 of the handbook). The coset failure "`D` is attained and `D ∉ λ + Γ`" at `D = 0` is (F-0). -/
theorem failZero_of_coset (hA : IsAttained ν p B L g (0 : ℝ))
    (hcos : (0 : ℝ) - lam ∉ valueGroup ν L) : FailZero ν p B L lam g 0 :=
  ⟨rfl, hA, fun h => hcos (by simpa using neg_mem h)⟩

/-- **Theorem 9.75.8, item 4, at `D < 0`** (Volume 9 of the handbook). The coset failure "`D` is attained and `D ∉ λ + Γ`" at `D < 0` is (F-P). A polynomial maximizer exists (Proposition 9.32.3, part 1). If it satisfied (P-all), it would give a t-coordinate (Corollary 9.68.2), and then `D ∈ λ + Γ` (Proposition 9.42.1 and Lemma 9.40.5). -/
theorem failP_of_coset (hW : IsFrame ν B L W lam) (hTV : TCoordinateValues ν p B L g)
    (hCI : CosetIndependence ν B L) (hPT : PartnerOfTie ν p B L W lam g)
    (hEM : ExistsMaximizer ν p B L W lam g) {D : ℝ}
    (hD : IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ)) (hA : IsAttained ν p B L g D)
    (hneg : D < 0) (hcos : D - lam ∉ valueGroup ν L) : FailP ν p B L W lam g D := by
  obtain ⟨F, hF⟩ := hEM D hD hA
  refine ⟨hneg, hA, F, hF, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨V, hV, lam', hFV⟩ := hPT D hD hA hneg F hF hall
  obtain ⟨hD', -⟩ := hTV V hV lam' hFV
  have hDl : D = lam' := WithTop.coe_inj.1 (hD.unique hD')
  exact hcos (hDl ▸ hCI V W lam' lam hFV hW)

/-- **Theorem 9.75.8 (the three failure modes)** (Volume 9 of the handbook). Let `(B, L, W)` be a frame, let `D = D_B(g)` be finite, and let `D ≤ 0` (Lemma 9.75.1, part 1). Then (C-step) fails if and only if (F-u), (F-0) or (F-P) holds. By `not_failU_and_failZero`, `not_failU_and_failP` and `not_failZero_and_failP`, exactly one of them holds then. -/
theorem not_cStep_iff (hW : IsFrame ν B L W lam) (hTV : TCoordinateValues ν p B L g)
    (hCI : CosetIndependence ν B L) (hPT : PartnerOfTie ν p B L W lam g)
    (hEM : ExistsMaximizer ν p B L W lam g) {D : ℝ}
    (hD : IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ)) (hle : D ≤ 0) :
    ¬ CStep ν p B L W lam g ↔
      FailU ν p B L g D ∨ FailZero ν p B L lam g D ∨ FailP ν p B L W lam g D := by
  constructor
  · intro h
    by_cases hA : IsAttained ν p B L g D
    · right
      rcases hle.lt_or_eq with hneg | h0
      · right
        by_cases hcos : D - lam ∈ valueGroup ν L
        · by_contra hP
          refine h ⟨D, hD, hA, hcos, fun _ F hF => ?_⟩
          intro j hj hj2
          by_contra hj'
          exact hP ⟨hneg, hA, F, hF, j, hj, hj2, hj'⟩
        · exact failP_of_coset hW hTV hCI hPT hEM hD hA hneg hcos
      · left
        subst h0
        refine failZero_of_coset hA fun hcos => h ⟨0, hD, hA, hcos, fun h => (lt_irrefl _ h).elim⟩
    · exact Or.inl hA
  · rintro (hu | h0 | hP) ⟨D', hD', hA', hcos', hP'⟩
    all_goals have hDD : D' = D := WithTop.coe_inj.1 (hD'.unique hD)
    all_goals subst hDD
    · exact hu hA'
    · obtain ⟨rfl, -, hl⟩ := h0
      exact hl (by simpa using neg_mem hcos')
    · obtain ⟨hneg, -, F, hF, j, hj, hj2, hj'⟩ := hP
      exact hj' (hP' hneg F hF j hj hj2)

/-- **Theorem 9.75.8, item 1** (Volume 9 of the handbook). Under (F-u) the class has no representative of degree `p` form, so Question 9.70.11 has a negative answer for it. This is Proposition 9.75.7. -/
theorem not_hasDegPRep_of_failU (hAD : AttainedOfDegPRep ν p B L g) {D : ℝ}
    (hD : IsLUB (frameSupSet ν p B L g) (D : WithTop ℝ)) (hu : FailU ν p B L g D) :
    ¬ HasDegPRep ν p B L g :=
  fun h => hu (hAD h D hD)

end Failure

end T5StepCriterion

end Singularity
