/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.FieldTheory.Perfect
import Singularity.Valuation.GradedPBasis

/-!
# The finite chain reduction and the truncation obstruction

This file is part of the Lean proof of Target T1 (milestone S10). It proves two lemmas of the proof about Artin-Schreier equations `θ ^ p - θ = g` over a field `K` with monomials `x ^ γ`.

The monomials are an additive character `x : AddChar Γ K`, so `x (γ + δ) = x γ * x δ`. In Target T1, `Γ = ℤ ^ m` and `x γ = x_1 ^ γ_1 * ... * x_m ^ γ_m`. The coefficients come from a perfect field `k` of characteristic `p` through a ring homomorphism `φ : k →+* K`. A finite Laurent sum is `∑ η ∈ S, φ (c η) * x η` for a finite set `S` of exponents.

## Main definitions

* `Singularity.laurentSum φ x S c`: the finite Laurent sum `∑ η ∈ S, φ (c η) * x η`.
* `Singularity.chainReduction p φ x S c n ρ`: the sum `∑ η ∈ S, φ (c η ^ (1 / p ^ n η)) * x (ρ η)`. Each term `c x ^ η` with `η = p ^ n • ρ` is replaced by `c ^ (1 / p ^ n) x ^ ρ`.

## Main results

* `Singularity.laurentSum_sub_chainReduction`: if `p ^ n η • ρ η = η` for each `η ∈ S`, then the Laurent sum minus its chain reduction is `y ^ p - y` for some `y ∈ K`.
* `Singularity.exists_pow_smul_eq_of_forall_ne`: if `η` is not divisible by all powers of `p`, then `η = p ^ n • ρ` with `ρ ∉ p Γ`.
* `Singularity.exists_pow_smul_ne_of_ne_zero`: in `Γ = ι → ℤ`, a nonzero `η` is not divisible by all powers of `p`.
* `Singularity.exists_finite_chain_reduction`: the finite telescoping reduction. A finite Laurent sum is congruent modulo `℘(K)` to a finite Laurent sum whose exponents are not in `p Γ`.
* `Singularity.valuation_sub_ne_of_truncation`: let `θ ^ p - θ = g`, let `b ∈ K` with `w (g - b) < v R`, and let `b - R = e ^ p - e`. If `v R > 1` is not the value of a `p`-th power, then `w (θ - e)` is not a value of `K`.
* `Singularity.value_not_mem_of_surviving_term`: the finite truncation obstruction. Let `b` be a Laurent sum with `w (g - b) < v (x ρ₀)`, where `x ^ ρ₀` is a term of `b` with `ρ₀ ∉ p Γ` and `v (x ρ₀) > 1`. If no other chain of `b` ends at `ρ₀` and `ρ₀` has the largest value among the reduced exponents, then some `w (θ - e)` with `e ∈ K` is not a value of `K`.
* `Singularity.not_immediateOver_of_surviving_term`: under the same hypotheses, `L` is not an immediate extension of `K`.

## The proof

For `ρ` with `p ^ n • ρ = η` put `d = φ (c ^ (1 / p ^ n)) * x ρ`. Then `d ^ (p ^ n) = φ c * x η`, so `φ c * x η - d = h ^ p - h` with `h = ∑_{i < n} d ^ (p ^ i)` (`Singularity.exists_pow_sub_self_eq_sub_of_pow_pow_eq`). The sum of these identities over `S` gives the reduction, because `y ↦ y ^ p - y` is additive in characteristic `p`.

For the obstruction, write `b - R = e ^ p - e` with the reduction `R`. Then `(θ - e) ^ p - (θ - e) = (g - b) + R`. The value of the right side is `v R`, because `w (g - b) < v R`. Since `v R > 1`, `w (θ - e) ^ p = v R`. If `w (θ - e) = v a`, then `v R = v a ^ p`, which is false. In the reduction, the term at `ρ₀` is `φ (c ρ₀) * x ρ₀`, because `ρ₀ ∉ p Γ` and no other chain ends at `ρ₀`. The other reduced terms have smaller values, so `v R = v (x ρ₀)`. If the values of the monomials are distinct and give all values of `K`, then `v (x ρ₀)` is not the value of a `p`-th power, because `ρ₀ ∉ p Γ`.

## What is not proved

* The truncation is a hypothesis. The file does not prove that an element of the henselization has a Laurent expansion, or that the expansion has finitely many terms of value larger than a given bound.
* The file does not choose the surviving term. The hypotheses state that it exists.
* Target T1 is not proved here. This file proves two lemmas of its proof. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.2, Lemmas 4.2.19 and 4.2.20 (the reduction of an Artin-Schreier equation).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
-/

open Finset

namespace Singularity

section Reduction

variable {k K Γ : Type*} [Field k] [Field K] [AddCommGroup Γ]

/-- **A finite Laurent sum.** The sum `∑ η ∈ S, φ (c η) * x η` of the monomials `x η` with the coefficients `φ (c η)`. -/
def laurentSum (φ : k →+* K) (x : AddChar Γ K) (S : Finset Γ) (c : Γ → k) : K :=
  ∑ η ∈ S, φ (c η) * x η

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- **The chain reduction of a Laurent sum.** Each term `φ (c η) * x η` is replaced by `φ (c η ^ (1 / p ^ n η)) * x (ρ η)`. When `p ^ n η • ρ η = η`, the two terms differ by an element `h ^ p - h`. -/
noncomputable def chainReduction (φ : k →+* K) (x : AddChar Γ K) (S : Finset Γ) (c : Γ → k)
    (n : Γ → ℕ) (ρ : Γ → Γ) : K :=
  ∑ η ∈ S, φ ((iterateFrobeniusEquiv k p (n η)).symm (c η)) * x (ρ η)

/-- **The telescoping identity.** If `p ^ n η • ρ η = η` for each `η ∈ S`, then the Laurent sum minus its chain reduction is `y ^ p - y` for some `y ∈ K`. -/
theorem laurentSum_sub_chainReduction [CharP K p] (φ : k →+* K) (x : AddChar Γ K)
    (S : Finset Γ) (c : Γ → k) {n : Γ → ℕ} {ρ : Γ → Γ} (hdec : ∀ η ∈ S, p ^ n η • ρ η = η) :
    ∃ y : K, y ^ p - y = laurentSum φ x S c - chainReduction p φ x S c n ρ := by
  have h : ∀ η ∈ S, ∃ h : K, h ^ p - h = φ (c η) * x η -
      φ ((iterateFrobeniusEquiv k p (n η)).symm (c η)) * x (ρ η) := by
    intro η hη
    refine exists_pow_sub_self_eq_sub_of_pow_pow_eq (n := n η) ?_
    have hc : ((iterateFrobeniusEquiv k p (n η)).symm (c η)) ^ p ^ n η = c η := by
      rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
    rw [mul_pow, ← map_pow, hc, ← AddChar.map_nsmul_eq_pow, hdec η hη]
  choose! h hh using h
  refine ⟨∑ η ∈ S, h η, ?_⟩
  rw [sum_pow_char, ← sum_sub_distrib, laurentSum, chainReduction, ← sum_sub_distrib]
  exact sum_congr rfl hh

omit [Fact p.Prime] in
variable {p} in
/-- **The reduced exponent.** If some power `p ^ N` does not divide `η`, then `η = p ^ n • ρ` for some `n` and some `ρ` that is not in `p Γ`. -/
theorem exists_pow_smul_eq_of_forall_ne {η : Γ} (hfin : ∃ N : ℕ, ∀ γ : Γ, p ^ N • γ ≠ η) :
    ∃ (n : ℕ) (ρ : Γ), p ^ n • ρ = η ∧ ∀ γ : Γ, p • γ ≠ ρ := by
  classical
  have hspec := Nat.find_spec hfin
  have hpos : 0 < Nat.find hfin := Nat.pos_of_ne_zero fun h0 =>
    hspec η (by rw [h0, pow_zero, one_smul])
  have hmin := Nat.find_min hfin (Nat.sub_lt hpos one_pos)
  simp only [not_forall, not_not] at hmin
  obtain ⟨ρ, hρ⟩ := hmin
  refine ⟨Nat.find hfin - 1, ρ, hρ, fun γ hγ => hspec γ ?_⟩
  have h : p ^ Nat.find hfin • γ = p ^ (Nat.find hfin - 1) • p • γ := by
    rw [← mul_smul, ← pow_succ, Nat.sub_add_cancel hpos]
  rw [h, hγ, hρ]

/-- In `Γ = ι → ℤ`, a nonzero `η` is not divisible by all powers of `p`. -/
theorem exists_pow_smul_ne_of_ne_zero {ι : Type*} {q : ℕ} (hq : 1 < q) {η : ι → ℤ}
    (hη : η ≠ 0) : ∃ N : ℕ, ∀ γ : ι → ℤ, q ^ N • γ ≠ η := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hη
  refine ⟨(η i).natAbs, fun γ hγ => ?_⟩
  have hγi := congrFun hγ i
  rw [Pi.smul_apply, nsmul_eq_mul] at hγi
  have hdvd : ((q ^ (η i).natAbs : ℕ) : ℤ) ∣ η i := ⟨γ i, hγi.symm⟩
  rw [Int.natCast_dvd] at hdvd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hi) hdvd
  exact absurd hle (not_le.2 (Nat.lt_pow_self hq))

/-- **The finite telescoping reduction.** Let each exponent `η ∈ S` be not divisible by some power of `p`. Then there are `n` and `ρ` with `p ^ n η • ρ η = η` and `ρ η ∉ p Γ` for each `η ∈ S`, and the Laurent sum minus its chain reduction is `y ^ p - y` for some `y ∈ K`. So a finite Laurent sum is congruent modulo `℘(K)` to a finite Laurent sum with exponents outside `p Γ`. -/
theorem exists_finite_chain_reduction [CharP K p] (φ : k →+* K) (x : AddChar Γ K)
    (S : Finset Γ) (c : Γ → k) (hfin : ∀ η ∈ S, ∃ N : ℕ, ∀ γ : Γ, p ^ N • γ ≠ η) :
    ∃ (n : Γ → ℕ) (ρ : Γ → Γ), (∀ η ∈ S, p ^ n η • ρ η = η) ∧
      (∀ η ∈ S, ∀ γ : Γ, p • γ ≠ ρ η) ∧
      ∃ y : K, y ^ p - y = laurentSum φ x S c - chainReduction p φ x S c n ρ := by
  have h := fun η hη => exists_pow_smul_eq_of_forall_ne (hfin η hη)
  choose! n ρ hdec hρ using h
  exact ⟨n, ρ, hdec, hρ, laurentSum_sub_chainReduction p φ x S c hdec⟩

end Reduction

section Obstruction

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
  {p : ℕ} [Fact p.Prime]

/-- **The obstruction of a truncation.** Let `w` extend `v`, let `θ ^ p - θ = g` in characteristic `p`, and let `b, R, e ∈ K` with `e ^ p - e = b - R` and `w (g - b) < v R`. If `v R > 1` and `v R` is not the value of a `p`-th power, then `w (θ - e)` is not a value of `K`. -/
theorem valuation_sub_ne_of_truncation [CharP L p] (hw : ∀ c : K, w (algebraMap K L c) = v c)
    {θ g : L} (hθ : θ ^ p - θ = g) {b R e : K} (he : e ^ p - e = b - R)
    (htrunc : w (g - algebraMap K L b) < v R) (hR : 1 < v R) (hRp : ∀ a : K, v R ≠ v a ^ p)
    (a : K) : w (θ - algebraMap K L e) ≠ v a := by
  intro h
  have h1 : (θ - algebraMap K L e) ^ p - (θ - algebraMap K L e) =
      (g - algebraMap K L b) + algebraMap K L R := by
    rw [sub_pow_sub_self_eq, hθ, ← map_pow, ← map_sub, he, map_sub]
    ring
  have h2 : w ((θ - algebraMap K L e) ^ p - (θ - algebraMap K L e)) = v R := by
    rw [h1, Valuation.map_add_eq_of_lt_right w (by rwa [hw]), hw]
  have h3 := valuation_pow_eq_of_one_lt_valuation_pow_sub_self w (Fact.out : p.Prime).two_le
    (h2 ▸ hR)
  rw [h2, h] at h3
  exact hRp a h3.symm

/-- **The value of a monomial outside `p Γ`.** Let the values of the monomials `x γ` be distinct and give all values of nonzero elements of `K`. If `ρ ∉ p Γ`, then `v (x ρ)` is not the value of a `p`-th power. -/
theorem valuation_addChar_ne_pow {Γ : Type*} [AddCommGroup Γ] (x : AddChar Γ K)
    (hgen : ∀ a : K, a ≠ 0 → ∃ γ : Γ, v a = v (x γ))
    (hinj : ∀ γ δ : Γ, v (x γ) = v (x δ) → γ = δ) {ρ : Γ} (hρ : ∀ γ : Γ, p • γ ≠ ρ) (a : K) :
    v (x ρ) ≠ v a ^ p := by
  intro h
  rcases eq_or_ne a 0 with rfl | ha
  · have hx : x ρ * x (-ρ) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero, Valuation.zero_iff] at h
    exact left_ne_zero_of_mul_eq_one hx h
  · obtain ⟨γ, hγ⟩ := hgen a ha
    rw [hγ, ← map_pow, ← AddChar.map_nsmul_eq_pow] at h
    exact hρ γ (hinj _ _ h).symm

variable {k Γ : Type*} [Field k] [AddCommGroup Γ] [CharP K p] [CharP k p] [PerfectRing k p]

omit [CharP K p] in
/-- The value of the chain reduction is the value of its surviving term `x ρ₀`. -/
theorem valuation_chainReduction_eq (φ : k →+* K) (hφ : ∀ a : k, a ≠ 0 → v (φ a) = 1)
    (x : AddChar Γ K) {S : Finset Γ} {c : Γ → k} {n : Γ → ℕ} {ρ : Γ → Γ}
    (hdec : ∀ η ∈ S, p ^ n η • ρ η = η) {ρ₀ : Γ} (hρ₀S : ρ₀ ∈ S) (hc₀ : c ρ₀ ≠ 0)
    (hρ₀ : ∀ γ : Γ, p • γ ≠ ρ₀) (hsurv : ∀ η ∈ S, η ≠ ρ₀ → ρ η ≠ ρ₀)
    (hdom : ∀ η ∈ S, ρ η ≠ ρ₀ → v (x (ρ η)) < v (x ρ₀)) :
    v (chainReduction p φ x S c n ρ) = v (x ρ₀) := by
  classical
  have hn : n ρ₀ = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hne
    apply hρ₀ (p ^ m • ρ ρ₀)
    rw [← mul_smul, ← pow_succ', ← hm, hdec ρ₀ hρ₀S]
  have hρρ₀ : ρ ρ₀ = ρ₀ := by
    have := hdec ρ₀ hρ₀S
    rwa [hn, pow_zero, one_smul] at this
  have hφle : ∀ a : k, v (φ a) ≤ 1 := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, map_zero]
      exact zero_le
    · exact (hφ a ha).le
  set f : Γ → K := fun η => φ ((iterateFrobeniusEquiv k p (n η)).symm (c η)) * x (ρ η)
    with hf
  have hlead : v (f ρ₀) = v (x ρ₀) := by
    have hne : (iterateFrobeniusEquiv k p (n ρ₀)).symm (c ρ₀) ≠ 0 := by
      intro h0
      apply hc₀
      rw [← RingEquiv.apply_symm_apply (iterateFrobeniusEquiv k p (n ρ₀)) (c ρ₀), h0, map_zero]
    rw [hf, map_mul, hφ _ hne, one_mul, hρρ₀]
  have hx0 : v (x ρ₀) ≠ 0 := by
    have hx : x ρ₀ * x (-ρ₀) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [Ne, Valuation.zero_iff]
    exact left_ne_zero_of_mul_eq_one hx
  have hrest : v (∑ η ∈ S.erase ρ₀, f η) < v (x ρ₀) := by
    refine Valuation.map_sum_lt v hx0 fun η hη => ?_
    have hηρ := hsurv η (mem_of_mem_erase hη) (ne_of_mem_erase hη)
    rw [hf, map_mul]
    exact (mul_le_of_le_one_left' (hφle _)).trans_lt (hdom η (mem_of_mem_erase hη) hηρ)
  rw [chainReduction, ← add_sum_erase S f hρ₀S, add_comm,
    Valuation.map_add_eq_of_lt_right v (hlead ▸ hrest), hlead]

/-- **The finite truncation obstruction.** Let `θ ^ p - θ = g` in an extension `L` of `K` of characteristic `p`, and let `b` be a finite Laurent sum with `w (g - b) < v (x ρ₀)`. Let `ρ₀ ∈ S` with `c ρ₀ ≠ 0`, `ρ₀ ∉ p Γ` and `v (x ρ₀) > 1`. Let `p ^ n η • ρ η = η` for each `η ∈ S`, let no other chain end at `ρ₀`, and let the other reduced exponents have values smaller than `v (x ρ₀)`. Let the values of the monomials be distinct and give all values of `K`. Then there is `e ∈ K` such that `w (θ - e)` is not a value of `K`. In additive notation, `w (θ - e) = ρ₀ / p` is not in the value group of `K`. -/
theorem value_not_mem_of_surviving_term [CharP L p]
    (hw : ∀ c : K, w (algebraMap K L c) = v c) (φ : k →+* K)
    (hφ : ∀ a : k, a ≠ 0 → v (φ a) = 1) (x : AddChar Γ K)
    (hgen : ∀ a : K, a ≠ 0 → ∃ γ : Γ, v a = v (x γ))
    (hinj : ∀ γ δ : Γ, v (x γ) = v (x δ) → γ = δ) {S : Finset Γ} {c : Γ → k} {n : Γ → ℕ}
    {ρ : Γ → Γ} (hdec : ∀ η ∈ S, p ^ n η • ρ η = η) {ρ₀ : Γ} (hρ₀S : ρ₀ ∈ S)
    (hc₀ : c ρ₀ ≠ 0) (hρ₀ : ∀ γ : Γ, p • γ ≠ ρ₀) (hsurv : ∀ η ∈ S, η ≠ ρ₀ → ρ η ≠ ρ₀)
    (hdom : ∀ η ∈ S, ρ η ≠ ρ₀ → v (x (ρ η)) < v (x ρ₀)) (hone : 1 < v (x ρ₀)) {θ g : L}
    (hθ : θ ^ p - θ = g) (htrunc : w (g - algebraMap K L (laurentSum φ x S c)) < v (x ρ₀)) :
    ∃ e : K, ∀ a : K, w (θ - algebraMap K L e) ≠ v a := by
  have hR := valuation_chainReduction_eq (p := p) φ hφ x hdec hρ₀S hc₀ hρ₀ hsurv hdom
  obtain ⟨e, he⟩ := laurentSum_sub_chainReduction p φ x S c hdec
  refine ⟨e, valuation_sub_ne_of_truncation hw hθ he (hR ▸ htrunc) (hR ▸ hone) ?_⟩
  rw [hR]
  exact valuation_addChar_ne_pow x hgen hinj hρ₀

/-- **A surviving term rules out an immediate extension.** Under the hypotheses of `Singularity.value_not_mem_of_surviving_term`, with `w` the valuation of an extension `L` that contains a root `θ` of `X ^ p - X - g`, the extension `L` is not immediate over `K`. -/
theorem not_immediateOver_of_surviving_term [CharP L p] (φ : k →+* K)
    (hφ : ∀ a : k, a ≠ 0 → v (φ a) = 1) (x : AddChar Γ K)
    (hgen : ∀ a : K, a ≠ 0 → ∃ γ : Γ, v a = v (x γ))
    (hinj : ∀ γ δ : Γ, v (x γ) = v (x δ) → γ = δ) {S : Finset Γ} {c : Γ → k} {n : Γ → ℕ}
    {ρ : Γ → Γ} (hdec : ∀ η ∈ S, p ^ n η • ρ η = η) {ρ₀ : Γ} (hρ₀S : ρ₀ ∈ S)
    (hc₀ : c ρ₀ ≠ 0) (hρ₀ : ∀ γ : Γ, p • γ ≠ ρ₀) (hsurv : ∀ η ∈ S, η ≠ ρ₀ → ρ η ≠ ρ₀)
    (hdom : ∀ η ∈ S, ρ η ≠ ρ₀ → v (x (ρ η)) < v (x ρ₀)) (hone : 1 < v (x ρ₀)) {θ g : L}
    (hθ : θ ^ p - θ = g) (htrunc : w (g - algebraMap K L (laurentSum φ x S c)) < v (x ρ₀)) :
    ¬ ImmediateOver v w := by
  intro hL
  obtain ⟨e, he⟩ := value_not_mem_of_surviving_term hL.valuation_algebraMap φ hφ x hgen hinj
    hdec hρ₀S hc₀ hρ₀ hsurv hdom hone hθ htrunc
  have hne : θ - algebraMap K L e ≠ 0 := fun h0 => he 0 (by rw [h0, map_zero, map_zero])
  obtain ⟨a, ha⟩ := hL.exists_valuation_eq _ hne
  exact he a ha

end Obstruction

end Singularity
