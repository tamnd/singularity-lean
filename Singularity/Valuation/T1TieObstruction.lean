/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ArtinSchreierTruncation
import Singularity.Valuation.T1TieTheorem

/-!
# The tie obstruction from a Hahn representative

This file is part of the Lean proof of Target T1 (milestone S10). It proves the hypothesis `Singularity.TieObstruction` of `Singularity/Valuation/T1TieTheorem.lean` (Steps 5 and 6 of the tie theorem, Volume 9, Theorem 4.4.2 of the handbook) from the results of `Singularity/Valuation/GradedPBasis.lean` and `Singularity/Valuation/ArtinSchreierTruncation.lean` and from an explicit hypothesis on the Hahn representative.

The setting is as in `Singularity/Valuation/ArtinSchreierTruncation.lean`. The field `K` has a valuation `v` and monomials `x : AddChar Γ K`. In Target T1, `Γ = ℤ ^ m`. The coefficients come from a perfect field `k` through `φ : k →+* K`. The field `L` is an immediate extension of `K` with the valuation `w`. The element `θ ∈ L` is a root of `X ^ p - X = f(t)`.

The hypothesis `Singularity.HahnRepresentative` states that the elements of a `K`-subalgebra `D` of `L` have Hahn expansions with coefficients in `k` (A9.5 of the transcript), and that the elements of `K` have only finitely many terms of value at least `r` for each `r > 0` (A9.7). The expansion is additive, it is compatible with the multiplication by a monomial of `K`, the expansion of a `p`-th power has its support in `p Γ`, and the value of an element is the value of its leading term. The Hahn embedding of Level 4 of the plan of Target T1 gives these properties for `D = K(θ)`.

## Main definitions

* `Singularity.HahnRepresentative v w φ x p D`: the Hahn expansions `coeff y : Γ → k` of the elements `y` of `D`, with the properties of A9.5 and A9.7.
* `Singularity.reducedCoeff p S c n ρ γ`: the coefficient of `x γ` in the chain reduction, the sum of the reduced coefficients of the terms `η ∈ S` with `ρ η = γ`.

## Main results

* `Singularity.HahnRepresentative.valuation_sub_laurentSum_lt`: the finite truncation. If a finite set `S` contains each exponent of `y` of value at least `r`, then `w (y - ∑ η ∈ S, coeff y η x η) < r`.
* `Singularity.chainReduction_eq_laurentSum`: the chain reduction is the Laurent sum of the reduced coefficients over the distinct reduced exponents.
* `Singularity.HahnRepresentative.pow_sub_self_ne_add`: the Artin-Schreier obstruction (Volume 9, Corollary 4.2.37 of the handbook). Let the support of `O` be outside `p Γ`, let the distance of `O` from `K` be `0`, and let `z` have a positive distance from `K`. Then `X ^ p - X = O + z` has no root in `L`.
* `Singularity.tieObstruction_of_hahn`: the hypothesis `TieObstruction` for `m = x μ`, when the distance of `f(t)` from `K` is `v (x μ)` and the values `f(a)` of the approximants are in `K`.
* `Singularity.tie_value_mem_pGroup_of_hahn`: the tie theorem `β_J ∈ pΓ` without the hypothesis `TieObstruction`.

## The form of `TieObstruction`

The hypothesis `TieObstruction` is not changed. It is not true for each `m` and each set `S`, so it is proved here under these conditions. The element `m` is the monomial `x μ` of `K`. The values `f(a)` for `a ∈ S` are elements of `K`, and the section `ι` is `φ`. The distance of `f(t)` from `K` is `v (x μ)` in cut form (`hdist_le` and `hdist_ge`). The hypothesis `∀ y, w m ≠ w y ^ p` of `TieObstruction` is used only to show that `μ ∉ p Γ`.

## The proof

Let `X ^ p - X = κ (f(t) - A)` with `κ = (x μ φ(c))⁻¹` and `A = f(a) ∈ K`. Then `X ^ p - X = O + z` with `O = κ θ ^ p` and `z = -κ θ - κ A`. The Artin-Schreier endpoint (`Singularity.artinSchreier_cut_iff`) gives `a₀ ∈ K` with `w (θ - a₀) < v (x μ)`. So the distance of `O` from `K` is `0`, and `w (z - c) < 1` for `c = -κ a₀ - κ A`. Since the support of `θ ^ p` is in `p Γ` and `μ ∉ p Γ`, the support of `O` is outside `p Γ`.

For the obstruction, the terms of `z` of value larger than `1` are finite by A9.7. Their reduced exponents form a finite set `B`. If each term of `O` of value larger than `1` had its exponent in `B`, then `O` minus a finite sum would have value at most `1`, and the residue of the immediate extension would give a contradiction with the distance `0`. So `O` has a term `x ρ₀` with `v (x ρ₀) > 1` and `ρ₀ ∉ B`. Truncate `O + z` at the value of `x ρ₀` (A9.7) and reduce the truncation. The only chain that ends at `ρ₀` is the chain of `ρ₀`, so the reduced coefficient at `ρ₀` is not zero. The reduced exponent `γ` of largest value has `v (x γ) ≥ v (x ρ₀)` and `γ ∉ p Γ`. Then `Singularity.value_not_mem_of_surviving_term` gives a value of `L` that is not a value of `K`. This is false in an immediate extension.

## What is not proved

* The hypothesis `HahnRepresentative` is not proved. The Hahn embedding of `K(θ)` with local finiteness (A9.5, A9.7) is Level 4 of the plan.
* The distance hypotheses `hdist_le` and `hdist_ge` are not proved. They state that the distance of `f(t)` from `K` is the value `v (x μ)` of the monomial `m = x μ`, with `v (x μ) ≥ 1`. This is the exact distance theorem A9.4 with the normalization of the tie.
* The hypothesis `GradedPBasis` and the immediate extension are hypotheses, as in `Singularity/Valuation/GradedPBasis.lean`.
* The tame base change, the Lucas theorem for `M` and the approximants are hypotheses, as in `Singularity/Valuation/T1TieTheorem.lean`.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.2, Lemma 4.2.36 and Corollary 4.2.37, and Section 4.4, Theorem 4.4.2.
-/

open Finset Polynomial

namespace Singularity

section Hahn

variable {k K L Γ Γ₀ : Type*} [Field k] [Field K] [Field L] [Algebra K L] [AddCommGroup Γ]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **A Hahn representative with local finiteness.** The function `coeff` gives the Hahn expansion `∑ η, coeff y η x η` of each element `y` of the `K`-subalgebra `D` of `L`, with coefficients in `k`. The expansion of `1` is `x 0`, the expansion is additive, and the multiplication by the monomial `φ a * x γ` of `K` multiplies the coefficients by `a` and shifts them by `γ`. The expansion of a `p`-th power has its support in `p Γ`. The value of `y` is the value of its leading term: each term has value at most `w y`, and some term has value `w y`. The elements of `K` have only finitely many terms of value at least `r` for each `r > 0`. This is A9.5 and A9.7 of the transcript. The Hahn embedding of `K(θ)` gives these properties for `D = K(θ)`. -/
structure HahnRepresentative (v : Valuation K Γ₀) (w : Valuation L Γ₀) (φ : k →+* K)
    (x : AddChar Γ K) (p : ℕ) (D : Subalgebra K L) where
  /-- The Hahn coefficients of an element of `L`. Only the elements of `D` are used. -/
  coeff : L → Γ → k
  /-- The coefficient of `1` at `0` is `1`. -/
  coeff_one_zero : coeff 1 0 = 1
  /-- The coefficients of `1` away from `0` are `0`. -/
  coeff_one_of_ne : ∀ η : Γ, η ≠ 0 → coeff 1 η = 0
  /-- The expansion is additive on `D`. -/
  coeff_add : ∀ y ∈ D, ∀ z ∈ D, ∀ η : Γ, coeff (y + z) η = coeff y η + coeff z η
  /-- The multiplication by a monomial of `K` multiplies and shifts the coefficients. -/
  coeff_monomial_mul : ∀ (a : k) (γ : Γ), ∀ y ∈ D, ∀ η : Γ,
    coeff (algebraMap K L (φ a * x γ) * y) η = a * coeff y (η - γ)
  /-- The support of a `p`-th power is in `p Γ`. -/
  coeff_pow : ∀ y ∈ D, ∀ η : Γ, coeff (y ^ p) η ≠ 0 → ∃ γ : Γ, p • γ = η
  /-- Each term has value at most the value of the element. -/
  valuation_le : ∀ y ∈ D, ∀ η : Γ, coeff y η ≠ 0 → v (x η) ≤ w y
  /-- A nonzero element has the value of one of its terms. -/
  exists_valuation_eq : ∀ y ∈ D, y ≠ 0 → ∃ η : Γ, coeff y η ≠ 0 ∧ w y = v (x η)
  /-- Local finiteness of the elements of `K` (A9.7): for each `r > 0`, only finitely many terms have value at least `r`. -/
  finite_coeff : ∀ (b : K) (r : Γ₀), 0 < r →
    {η : Γ | coeff (algebraMap K L b) η ≠ 0 ∧ r ≤ v (x η)}.Finite

/-- A monomial is not zero. -/
theorem addChar_ne_zero (x : AddChar Γ K) (γ : Γ) : x γ ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] : x γ * x (-γ) = 1)

namespace HahnRepresentative

variable {v : Valuation K Γ₀} {w : Valuation L Γ₀} {φ : k →+* K} {x : AddChar Γ K} {p : ℕ}
  {D : Subalgebra K L} (H : HahnRepresentative v w φ x p D)

/-- The coefficients of `0` are `0`. -/
theorem coeff_zero (η : Γ) : H.coeff 0 η = 0 := by
  simpa using H.coeff_monomial_mul 0 0 1 D.one_mem η

/-- The coefficients of `-y` are the negatives of the coefficients of `y`. -/
theorem coeff_neg {y : L} (hy : y ∈ D) (η : Γ) : H.coeff (-y) η = -H.coeff y η := by
  simpa using H.coeff_monomial_mul (-1) 0 y hy η

/-- The expansion is compatible with subtraction. -/
theorem coeff_sub {y z : L} (hy : y ∈ D) (hz : z ∈ D) (η : Γ) :
    H.coeff (y - z) η = H.coeff y η - H.coeff z η := by
  rw [sub_eq_add_neg, H.coeff_add y hy (-z) (neg_mem hz), H.coeff_neg hz, ← sub_eq_add_neg]

/-- The expansion of a monomial `φ a * x γ` of `K`. -/
theorem coeff_monomial [DecidableEq Γ] (a : k) (γ η : Γ) :
    H.coeff (algebraMap K L (φ a * x γ)) η = if η = γ then a else 0 := by
  have h := H.coeff_monomial_mul a γ 1 D.one_mem η
  rw [mul_one] at h
  rw [h]
  split_ifs with hη
  · rw [hη, sub_self, H.coeff_one_zero, mul_one]
  · rw [H.coeff_one_of_ne _ (sub_ne_zero.2 hη), mul_zero]

/-- The expansion of a finite Laurent sum. -/
theorem coeff_laurentSum [DecidableEq Γ] (S : Finset Γ) (c : Γ → k) (η : Γ) :
    H.coeff (algebraMap K L (laurentSum φ x S c)) η = if η ∈ S then c η else 0 := by
  unfold laurentSum
  induction S using Finset.induction_on with
  | empty => simp [H.coeff_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, map_add, H.coeff_add _ (D.algebraMap_mem _) _ (D.algebraMap_mem _),
      H.coeff_monomial, ih]
    by_cases h : η = a
    · subst h
      simp [ha]
    · simp [h]

/-- The expansion of `y` minus its truncation to `S`. -/
theorem coeff_sub_laurentSum [DecidableEq Γ] {y : L} (hy : y ∈ D) (S : Finset Γ) (η : Γ) :
    H.coeff (y - algebraMap K L (laurentSum φ x S (H.coeff y))) η =
      if η ∈ S then 0 else H.coeff y η := by
  rw [H.coeff_sub hy (D.algebraMap_mem _), H.coeff_laurentSum]
  split_ifs <;> simp

/-- If each term of `y` has value at most `r`, then `w y ≤ r`. -/
theorem valuation_le_of_coeff {y : L} (hy : y ∈ D) {r : Γ₀}
    (h : ∀ η : Γ, H.coeff y η ≠ 0 → v (x η) ≤ r) : w y ≤ r := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [map_zero]
    exact zero_le
  · obtain ⟨η, hη, hw⟩ := H.exists_valuation_eq y hy hy0
    rw [hw]
    exact h η hη

/-- If `0 < r` and each term of `y` has value less than `r`, then `w y < r`. -/
theorem valuation_lt_of_coeff {y : L} (hy : y ∈ D) {r : Γ₀} (hr : 0 < r)
    (h : ∀ η : Γ, H.coeff y η ≠ 0 → v (x η) < r) : w y < r := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rwa [map_zero]
  · obtain ⟨η, hη, hw⟩ := H.exists_valuation_eq y hy hy0
    rw [hw]
    exact h η hη

/-- Two elements that are close agree at the exponents of large value. -/
theorem coeff_eq_of_valuation_sub_lt {y z : L} (hy : y ∈ D) (hz : z ∈ D) {η : Γ}
    (h : w (y - z) < v (x η)) : H.coeff y η = H.coeff z η := by
  by_contra hne
  have h1 : H.coeff (y - z) η ≠ 0 := by
    rw [H.coeff_sub hy hz]
    exact sub_ne_zero.2 hne
  exact absurd (H.valuation_le _ (sub_mem hy hz) η h1) (not_le.2 h)

/-- **Local finiteness near `K`.** Let `r > 0`. If some `b ∈ K` has `w (y - b) < r`, then `y` has only finitely many terms of value at least `r`. -/
theorem finite_coeff_of_exists {y : L} (hy : y ∈ D) {r : Γ₀} (hr : 0 < r)
    (h : ∃ b : K, w (y - algebraMap K L b) < r) :
    {η : Γ | H.coeff y η ≠ 0 ∧ r ≤ v (x η)}.Finite := by
  obtain ⟨b, hb⟩ := h
  refine (H.finite_coeff b r hr).subset fun η hη => ⟨?_, hη.2⟩
  rw [← H.coeff_eq_of_valuation_sub_lt hy (D.algebraMap_mem b) (hb.trans_le hη.2)]
  exact hη.1

/-- **The finite truncation.** Let `0 < r` and let the finite set `S` contain each exponent of `y` of value at least `r`. Then `w (y - ∑ η ∈ S, φ (coeff y η) * x η) < r`. -/
theorem valuation_sub_laurentSum_lt {y : L} (hy : y ∈ D) {r : Γ₀} (hr : 0 < r)
    {S : Finset Γ} (hS : ∀ η : Γ, H.coeff y η ≠ 0 → r ≤ v (x η) → η ∈ S) :
    w (y - algebraMap K L (laurentSum φ x S (H.coeff y))) < r := by
  classical
  refine H.valuation_lt_of_coeff (sub_mem hy (D.algebraMap_mem _)) hr fun η hη => ?_
  rw [H.coeff_sub_laurentSum hy] at hη
  split_ifs at hη with hηS
  · exact absurd rfl hη
  · exact not_le.1 fun hle => hηS (hS η hη hle)

/-- **The truncation at the value `r`.** Let the finite set `S` contain each exponent of `y` of value larger than `r`. Then `w (y - ∑ η ∈ S, φ (coeff y η) * x η) ≤ r`. -/
theorem valuation_sub_laurentSum_le {y : L} (hy : y ∈ D) {r : Γ₀} {S : Finset Γ}
    (hS : ∀ η : Γ, H.coeff y η ≠ 0 → r < v (x η) → η ∈ S) :
    w (y - algebraMap K L (laurentSum φ x S (H.coeff y))) ≤ r := by
  classical
  refine H.valuation_le_of_coeff (sub_mem hy (D.algebraMap_mem _)) fun η hη => ?_
  rw [H.coeff_sub_laurentSum hy] at hη
  split_ifs at hη with hηS
  · exact absurd rfl hη
  · exact not_lt.1 fun hlt => hηS (hS η hη hlt)

end HahnRepresentative

/-- **The reduced exponents.** If each nonzero `η` is not divisible by some power of `p`, then there are `n` and `ρ` with `p ^ n η • ρ η = η` for each `η`, and `ρ η ∉ p Γ` for each `η ≠ 0`. -/
theorem exists_reduction {p : ℕ} (hΓ : ∀ η : Γ, η ≠ 0 → ∃ N : ℕ, ∀ γ : Γ, p ^ N • γ ≠ η) :
    ∃ (n : Γ → ℕ) (ρ : Γ → Γ), (∀ η, p ^ n η • ρ η = η) ∧
      ∀ η, η ≠ 0 → ∀ γ : Γ, p • γ ≠ ρ η := by
  have h : ∀ η : Γ, ∃ nρ : ℕ × Γ, p ^ nρ.1 • nρ.2 = η ∧ (η ≠ 0 → ∀ γ : Γ, p • γ ≠ nρ.2) := by
    intro η
    rcases eq_or_ne η 0 with rfl | hη
    · exact ⟨(0, 0), by simp, fun h => absurd rfl h⟩
    · obtain ⟨n, ρ, h1, h2⟩ := exists_pow_smul_eq_of_forall_ne (hΓ η hη)
      exact ⟨(n, ρ), h1, fun _ => h2⟩
  choose nρ hnρ using h
  exact ⟨fun η => (nρ η).1, fun η => (nρ η).2, fun η => (hnρ η).1, fun η => (hnρ η).2⟩

/-- An exponent outside `p Γ` is its own reduced exponent. -/
theorem eq_of_pow_smul_eq {p n : ℕ} {ρ η : Γ} (h : p ^ n • ρ = η) (hη : ∀ γ : Γ, p • γ ≠ η) :
    ρ = η := by
  cases n with
  | zero => rwa [pow_zero, one_smul] at h
  | succ m => exact (hη (p ^ m • ρ) (by rw [← mul_smul, ← pow_succ', h])).elim

section Regroup

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- **The reduced coefficient.** The coefficient of `x γ` in the chain reduction: the sum of `c η ^ (1 / p ^ n η)` over the `η ∈ S` with `ρ η = γ`. -/
noncomputable def reducedCoeff [DecidableEq Γ] (S : Finset Γ) (c : Γ → k) (n : Γ → ℕ)
    (ρ : Γ → Γ) (γ : Γ) : k :=
  ∑ η ∈ S with ρ η = γ, (iterateFrobeniusEquiv k p (n η)).symm (c η)

/-- **The grouped chain reduction.** The chain reduction is the Laurent sum of the reduced coefficients over the reduced exponents with a nonzero reduced coefficient. -/
theorem chainReduction_eq_laurentSum [DecidableEq Γ] [DecidableEq k] (φ : k →+* K)
    (x : AddChar Γ K) (S : Finset Γ) (c : Γ → k) (n : Γ → ℕ) (ρ : Γ → Γ) :
    chainReduction p φ x S c n ρ = laurentSum φ x
      ((S.image ρ).filter fun γ => reducedCoeff p S c n ρ γ ≠ 0) (reducedCoeff p S c n ρ) := by
  rw [laurentSum, sum_filter_of_ne, chainReduction,
    ← sum_fiberwise_of_maps_to (s := S) (t := S.image ρ) (g := ρ)
      (fun η hη => mem_image_of_mem ρ hη)]
  · refine sum_congr rfl fun γ _ => ?_
    rw [reducedCoeff, map_sum, sum_mul]
    exact sum_congr rfl fun η hη => by rw [(mem_filter.1 hη).2]
  · intro γ _ hne h0
    apply hne
    rw [h0, map_zero, zero_mul]

end Regroup

section Obstruction

variable {v : Valuation K Γ₀} {w : Valuation L Γ₀} {φ : k →+* K} {x : AddChar Γ K} {p : ℕ}
  {D : Subalgebra K L} [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] [CharP L p]

/-- **The Artin-Schreier obstruction.** This is Volume 9, Corollary 4.2.37 of the handbook. Let `L` be an immediate extension of `K` with a Hahn representative on `D`. Let `O, z ∈ D`. Let the support of `O` be outside `p Γ`, let `1 ≤ w (O - b)` for each `b ∈ K`, and let `w (O - b) < r` for some `b ∈ K` for each `r > 1`. So the distance of `O` from `K` is `0`. Let `w (z - c) < 1` for some `c ∈ K`. Then `X ^ p - X = O + z` has no root in `L`. -/
theorem HahnRepresentative.pow_sub_self_ne_add (H : HahnRepresentative v w φ x p D)
    (hL : ImmediateOver v w) (hφ : ∀ a : k, a ≠ 0 → v (φ a) = 1)
    (hgen : ∀ a : K, a ≠ 0 → ∃ γ : Γ, v a = v (x γ))
    (hinj : ∀ γ δ : Γ, v (x γ) = v (x δ) → γ = δ)
    (hΓ : ∀ η : Γ, η ≠ 0 → ∃ N : ℕ, ∀ γ : Γ, p ^ N • γ ≠ η) {O z : L} (hO : O ∈ D)
    (hz : z ∈ D) (hodd : ∀ η : Γ, H.coeff O η ≠ 0 → ∀ γ : Γ, p • γ ≠ η)
    (hO1 : ∀ b : K, 1 ≤ w (O - algebraMap K L b))
    (hO2 : ∀ r : Γ₀, 1 < r → ∃ b : K, w (O - algebraMap K L b) < r)
    (hzc : ∃ c : K, w (z - algebraMap K L c) < 1) (X : L) : X ^ p - X ≠ O + z := by
  classical
  intro hX
  have hv0 : v (x 0) = 1 := by rw [AddChar.map_zero_eq_one, map_one]
  have hcW : ∀ η, H.coeff (O + z) η = H.coeff O η + H.coeff z η := H.coeff_add O hO z hz
  -- the terms of `z` of value larger than `1`
  have hZfin : {η : Γ | H.coeff z η ≠ 0 ∧ 1 < v (x η)}.Finite := by
    obtain ⟨c, hc⟩ := hzc
    refine (H.finite_coeff c 1 zero_lt_one).subset fun η hη => ⟨?_, hη.2.le⟩
    rw [← H.coeff_eq_of_valuation_sub_lt hz (D.algebraMap_mem c) (hc.trans hη.2)]
    exact hη.1
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset Γ, ∀ η, η ∈ Z ↔ H.coeff z η ≠ 0 ∧ 1 < v (x η) :=
    ⟨hZfin.toFinset, fun η => hZfin.mem_toFinset⟩
  obtain ⟨n, ρ, hdec, hred⟩ := exists_reduction hΓ
  -- a term of `O` of value larger than `1` whose exponent is not a reduced exponent of `z`
  obtain ⟨ρ₀, hρ₀O, hρ₀1, hρ₀B⟩ :
      ∃ ρ₀, H.coeff O ρ₀ ≠ 0 ∧ 1 < v (x ρ₀) ∧ ρ₀ ∉ Z.image ρ := by
    by_contra hne
    push Not at hne
    have hle : w (O - algebraMap K L (laurentSum φ x (Z.image ρ) (H.coeff O))) ≤ 1 :=
      H.valuation_sub_laurentSum_le hO hne
    obtain ⟨c, hc⟩ := hL.exists_valuation_sub_lt_one _ (le_antisymm hle (hO1 _))
    rw [sub_sub, ← map_add] at hc
    exact absurd (hO1 _) (not_le.2 hc)
  have hρρ₀ : ρ ρ₀ = ρ₀ := eq_of_pow_smul_eq (hdec ρ₀) (hodd ρ₀ hρ₀O)
  have hzρ₀ : H.coeff z ρ₀ = 0 := by
    by_contra h
    apply hρ₀B
    rw [← hρρ₀]
    exact mem_image_of_mem ρ ((hZ ρ₀).2 ⟨h, hρ₀1⟩)
  -- the truncation of `O + z` at the value of `x ρ₀`
  have hSfin : {η : Γ | H.coeff (O + z) η ≠ 0 ∧ v (x ρ₀) ≤ v (x η)}.Finite := by
    refine ((H.finite_coeff_of_exists hO (zero_lt_one.trans hρ₀1) (hO2 _ hρ₀1)).union hZfin).subset fun η hη => ?_
    by_cases hzη : H.coeff z η = 0
    · have h1 : H.coeff O η ≠ 0 := by
        have h2 := hη.1
        rwa [hcW, hzη, add_zero] at h2
      exact Or.inl ⟨h1, hη.2⟩
    · exact Or.inr ⟨hzη, hρ₀1.trans_le hη.2⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset Γ, ∀ η, η ∈ S ↔ H.coeff (O + z) η ≠ 0 ∧ v (x ρ₀) ≤ v (x η) :=
    ⟨hSfin.toFinset, fun η => hSfin.mem_toFinset⟩
  have htr : w (O + z - algebraMap K L (laurentSum φ x S (H.coeff (O + z)))) < v (x ρ₀) :=
    H.valuation_sub_laurentSum_lt (add_mem hO hz) (zero_lt_one.trans hρ₀1)
      fun η hη hle => (hS η).2 ⟨hη, hle⟩
  have hS0 : ∀ η ∈ S, η ≠ 0 := by
    rintro η hη rfl
    have h := ((hS 0).1 hη).2
    rw [hv0] at h
    exact absurd (hρ₀1.trans_le h) (lt_irrefl 1)
  -- only the chain of `ρ₀` ends at `ρ₀`
  have hfib : ∀ η ∈ S, ρ η = ρ₀ → η = ρ₀ := by
    intro η hη hηρ
    obtain ⟨hWη, hrη⟩ := (hS η).1 hη
    by_cases hzη : H.coeff z η = 0
    · rw [hcW, hzη, add_zero] at hWη
      exact (eq_of_pow_smul_eq (hdec η) (hodd η hWη)).symm.trans hηρ
    · have h := mem_image_of_mem ρ ((hZ η).2 ⟨hzη, hρ₀1.trans_le hrη⟩)
      rw [hηρ] at h
      exact absurd h hρ₀B
  have hρ₀S : ρ₀ ∈ S := (hS ρ₀).2 ⟨by rw [hcW, hzρ₀, add_zero]; exact hρ₀O, le_rfl⟩
  -- the reduction of the truncation, grouped by the reduced exponents
  obtain ⟨e, he⟩ := laurentSum_sub_chainReduction p φ x S (H.coeff (O + z)) (n := n) (ρ := ρ)
    fun η _ => hdec η
  set C := reducedCoeff p S (H.coeff (O + z)) n ρ with hC
  obtain ⟨T, hT, hR⟩ : ∃ T : Finset Γ, (∀ γ, γ ∈ T ↔ γ ∈ S.image ρ ∧ C γ ≠ 0) ∧
      chainReduction p φ x S (H.coeff (O + z)) n ρ = laurentSum φ x T C :=
    ⟨_, fun γ => mem_filter, chainReduction_eq_laurentSum p φ x S _ n ρ⟩
  have hCρ₀ : C ρ₀ ≠ 0 := by
    have h : C ρ₀ = (iterateFrobeniusEquiv k p (n ρ₀)).symm (H.coeff (O + z) ρ₀) := by
      rw [hC, reducedCoeff]
      exact sum_eq_single_of_mem ρ₀ (mem_filter.2 ⟨hρ₀S, hρρ₀⟩) fun η hη hne =>
        absurd (hfib η (mem_filter.1 hη).1 (mem_filter.1 hη).2) hne
    rw [h]
    intro h0
    apply ((hS ρ₀).1 hρ₀S).1
    rw [← RingEquiv.apply_symm_apply (iterateFrobeniusEquiv k p (n ρ₀)) (H.coeff (O + z) ρ₀),
      h0, map_zero]
  have hρ₀T : ρ₀ ∈ T := (hT ρ₀).2 ⟨mem_image.2 ⟨ρ₀, hρ₀S, hρρ₀⟩, hCρ₀⟩
  -- the reduced exponent of largest value
  obtain ⟨γ, hγT, hγmax⟩ := exists_max_image T (fun γ => v (x γ)) ⟨ρ₀, hρ₀T⟩
  have hγ : ∀ δ : Γ, p • δ ≠ γ := by
    obtain ⟨η, hη, hηγ⟩ := mem_image.1 ((hT γ).1 hγT).1
    rw [← hηγ]
    exact hred η (hS0 η hη)
  have hrγ : v (x ρ₀) ≤ v (x γ) := hγmax ρ₀ hρ₀T
  have hθ' : (X - algebraMap K L e) ^ p - (X - algebraMap K L e) =
      O + z - algebraMap K L (laurentSum φ x S (H.coeff (O + z)) -
        chainReduction p φ x S (H.coeff (O + z)) n ρ) := by
    rw [sub_pow_sub_self_eq, hX, ← map_pow, ← map_sub, he]
  have htr' : w (O + z - algebraMap K L (laurentSum φ x S (H.coeff (O + z)) -
      chainReduction p φ x S (H.coeff (O + z)) n ρ) - algebraMap K L (laurentSum φ x T C)) <
        v (x γ) := by
    rw [hR, RingHom.map_sub, show ∀ u s q : L, u - (s - q) - q = u - s from fun u s q => by ring]
    exact htr.trans_le hrγ
  obtain ⟨e', he'⟩ := value_not_mem_of_surviving_term (p := p) hL.valuation_algebraMap φ hφ x
    hgen hinj (S := T) (c := C) (n := fun _ => 0) (ρ := id) (fun η _ => by simp) hγT
    ((hT γ).1 hγT).2 hγ (fun η _ hne => hne)
    (fun η hη hne => lt_of_le_of_ne (hγmax η hη) fun h => hne (hinj _ _ h))
    (hρ₀1.trans_le hrγ) hθ' htr'
  have hne : X - algebraMap K L e - algebraMap K L e' ≠ 0 := fun h0 =>
    he' 0 (by rw [h0, map_zero, map_zero])
  obtain ⟨a, ha⟩ := hL.exists_valuation_eq _ hne
  exact he' a ha

end Obstruction

end Hahn

section Tie

variable {k K N L Γ Γ₀ ιB : Type*} [Field k] [Field K] [Field N] [Field L] [Algebra K N]
  [Algebra N L] [Algebra K L] [IsScalarTower K N L] [AddCommGroup Γ]
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype ιB] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
  {φ : k →+* K} {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] [CharP L p]

/-- **The tie obstruction from a Hahn representative.** This proves the hypothesis `TieObstruction` of `Singularity.tie_value_mem_pGroup` for `m = x μ`. Let `x` be a graded `p`-basis of `K`, let `L` be an immediate extension of `K` with an archimedean value group, and let `D ⊆ L` have a Hahn representative. Let `θ ∈ D` with `θ ^ p - θ = f(t)`. Let the distance of `f(t)` from `K` be `v (x μ) ≥ 1` in cut form: `v (x μ) ≤ w (f(t) - c)` for each `c ∈ K`, and for each `r > v (x μ)` some `c ∈ K` has `w (f(t) - c) < r`. Let `f(a) ∈ K` for each `a ∈ S`, and let `ι = φ`. Then `TieObstruction wN ι p f t (x μ) S` holds for each valuation `wN` of `N`. -/
theorem tieObstruction_of_hahn [MulArchimedean Γ₀] {xB : ιB → K} {x : AddChar Γ K}
    {D : Subalgebra K L} (hB : GradedPBasis v p xB) (H : HahnRepresentative v w φ x p D)
    (hL : ImmediateOver v w) (hφ : ∀ a : k, a ≠ 0 → v (φ a) = 1)
    (hgen : ∀ a : K, a ≠ 0 → ∃ γ : Γ, v a = v (x γ))
    (hinj : ∀ γ δ : Γ, v (x γ) = v (x δ) → γ = δ)
    (hΓ : ∀ η : Γ, η ≠ 0 → ∃ N : ℕ, ∀ γ : Γ, p ^ N • γ ≠ η) (wN : Valuation N Γ₀)
    (ι : k →+* N) (hι : ∀ a : k, ι a = algebraMap K N (φ a)) (f : N[X]) (t : N) (S : Set N)
    (hS : ∀ a ∈ S, ∃ A : K, f.eval a = algebraMap K N A) {θ : L} (hθD : θ ∈ D)
    (hθ : θ ^ p - θ = algebraMap N L (f.eval t)) {μ : Γ} (hμ : 1 ≤ v (x μ))
    (hdist_le : ∀ c : K, v (x μ) ≤ w (algebraMap N L (f.eval t) - algebraMap K L c))
    (hdist_ge : ∀ r : Γ₀, v (x μ) < r →
      ∃ c : K, w (algebraMap N L (f.eval t) - algebraMap K L c) < r) :
    TieObstruction wN ι p f t (algebraMap K N (x μ)) S := by
  intro hm c hc a ha X hX
  -- `μ ∉ p Γ` and `v (x μ) > 1`
  have hμp : ∀ γ : Γ, p • γ ≠ μ := by
    rintro γ rfl
    apply hm (algebraMap K N (x γ))
    rw [AddChar.map_nsmul_eq_pow, map_pow, map_pow]
  have hμ1 : 1 < v (x μ) := by
    refine lt_of_le_of_ne hμ fun h => hμp 0 ?_
    rw [smul_zero]
    exact hinj 0 μ (by rw [AddChar.map_zero_eq_one, map_one, h])
  have hpos : 0 < v (x μ) := zero_lt_one.trans hμ1
  -- an approximation `a₀` of `θ` with `w (θ - a₀) < v (x μ)`
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : K, w (θ - algebraMap K L a₀) < v (x μ) :=
    (artinSchreier_cut_iff hB hL hθ hμ1).2
      (hdist_ge _ (lt_self_pow₀ hμ1 (Fact.out : p.Prime).one_lt))
  -- the scaling `κ = (x μ φ(c))⁻¹`
  obtain ⟨κ, hκdef⟩ : ∃ κ : K, κ = φ c⁻¹ * x (-μ) := ⟨_, rfl⟩
  have hκ : (algebraMap K N (x μ) * ι c)⁻¹ = algebraMap K N κ := by
    rw [hκdef, hι, ← map_mul, ← map_inv₀, map_inv₀ φ, AddChar.map_neg_eq_inv, mul_inv, mul_comm]
  have hκv : v κ * v (x μ) = 1 := by
    rw [hκdef, Valuation.map_mul, hφ _ (inv_ne_zero hc), one_mul, ← Valuation.map_mul,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, map_one]
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hκv
    exact zero_ne_one hκv
  have hinvL : algebraMap K L κ * (algebraMap K L κ)⁻¹ = 1 :=
    mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hκ0)
  have hκu : ∀ u : L, w (algebraMap K L κ * u) * v (x μ) = w u := fun u => by
    rw [Valuation.map_mul, hL.valuation_algebraMap, mul_right_comm, hκv, one_mul]
  -- the support of `O = κ θ ^ p` is outside `p Γ`
  have hodd : ∀ η : Γ, H.coeff (algebraMap K L κ * θ ^ p) η ≠ 0 → ∀ γ : Γ, p • γ ≠ η := by
    intro η hη γ hγ
    rw [hκdef, H.coeff_monomial_mul _ _ _ (pow_mem hθD p), sub_neg_eq_add] at hη
    obtain ⟨δ, hδ⟩ := H.coeff_pow θ hθD _ (right_ne_zero_of_mul hη)
    apply hμp (δ - γ)
    rw [smul_sub, hδ, hγ, add_sub_cancel_left]
  -- the distance of `O` from `K` is `0`
  have hO1 : ∀ b : K, 1 ≤ w (algebraMap K L κ * θ ^ p - algebraMap K L b) := by
    intro b
    have hb : algebraMap K L κ * θ ^ p - algebraMap K L b = algebraMap K L κ *
        ((θ ^ p - θ - algebraMap K L (κ⁻¹ * b - a₀)) + (θ - algebraMap K L a₀)) := by
      rw [map_sub, map_mul, map_inv₀]
      linear_combination (algebraMap K L b) * hinvL
    rw [hb, ← mul_le_mul_iff_left₀ hpos, one_mul, hκu, hθ,
      Valuation.map_add_eq_of_lt_left _ (ha₀.trans_le (hdist_le _))]
    exact hdist_le _
  have hO2 : ∀ r : Γ₀, 1 < r → ∃ b : K, w (algebraMap K L κ * θ ^ p - algebraMap K L b) < r := by
    intro r hr
    have hlt : v (x μ) < r * v (x μ) := by
      simpa using (mul_lt_mul_iff_left₀ hpos).2 hr
    obtain ⟨c₁, hc₁⟩ := hdist_ge _ hlt
    refine ⟨κ * (c₁ + a₀), ?_⟩
    have hb : algebraMap K L κ * θ ^ p - algebraMap K L (κ * (c₁ + a₀)) = algebraMap K L κ *
        ((θ ^ p - θ - algebraMap K L c₁) + (θ - algebraMap K L a₀)) := by
      rw [map_mul, map_add]
      ring
    rw [hb, ← mul_lt_mul_iff_left₀ hpos, hκu, hθ]
    exact Valuation.map_add_lt _ hc₁ (ha₀.trans hlt)
  -- `z = -κ θ - κ A` has a positive distance from `K`
  obtain ⟨A, hA⟩ := hS a ha
  have hz : ∃ c' : K, w (-(algebraMap K L κ * θ) - algebraMap K L κ * algebraMap K L A -
      algebraMap K L c') < 1 := by
    refine ⟨-(κ * a₀) - κ * A, ?_⟩
    have hb : -(algebraMap K L κ * θ) - algebraMap K L κ * algebraMap K L A -
        algebraMap K L (-(κ * a₀) - κ * A) =
          algebraMap K L κ * (-(θ - algebraMap K L a₀)) := by
      rw [map_sub, map_neg, map_mul, map_mul]
      ring
    rw [hb, ← mul_lt_mul_iff_left₀ hpos, hκu, one_mul, Valuation.map_neg]
    exact ha₀
  -- the root `X` gives a root of `X ^ p - X = O + z` in `L`
  have hY : algebraMap N L X ^ p - algebraMap N L X = algebraMap K L κ * θ ^ p +
      (-(algebraMap K L κ * θ) - algebraMap K L κ * algebraMap K L A) := by
    rw [← map_pow, ← map_sub, hX, hκ, hA, map_mul, map_sub, ← hθ,
      IsScalarTower.algebraMap_apply K N L κ, IsScalarTower.algebraMap_apply K N L A]
    ring
  exact H.pow_sub_self_ne_add hL hφ hgen hinj hΓ (mul_mem (D.algebraMap_mem _) (pow_mem hθD p))
    (sub_mem (neg_mem (mul_mem (D.algebraMap_mem _) hθD))
      (mul_mem (D.algebraMap_mem _) (D.algebraMap_mem _)))
    hodd hO1 hO2 hz _ hY

/-- **The tie theorem without `TieObstruction`.** This is `β_J ∈ pΓ` of Volume 9, Theorem 4.4.2 of the handbook, with `Γ = σ → ℤ` and `m = x μ`. Use the hypotheses of `Singularity.tie_value_mem_pGroup` other than `TieObstruction`, the hypotheses of `Singularity.tieObstruction_of_hahn`, and let the valuation `w` of `L` extend the valuation `wN` of `N`. Then the value of `(D^[J] f)(t)` is the value of the monomial `x (p • γ)` for some `γ`. -/
theorem tie_value_mem_pGroup_of_hahn {σ : Type*} [MulArchimedean Γ₀] [CharP N p] [IsAlgClosed k]
    {wN : Valuation N Γ₀} [HenselianLocalRing wN.valuationSubring] {xB : ιB → K}
    {x : AddChar (σ → ℤ) K} {D : Subalgebra K L} (hB : GradedPBasis v p xB)
    (H : HahnRepresentative v w φ x p D) (hL : ImmediateOver v w)
    (hNL : ∀ y : N, w (algebraMap N L y) = wN y) (hφ : ∀ a : k, a ≠ 0 → v (φ a) = 1)
    (hgen : ∀ a : K, a ≠ 0 → ∃ γ : σ → ℤ, v a = v (x γ))
    (hinj : ∀ γ δ : σ → ℤ, v (x γ) = v (x δ) → γ = δ) (f : N[X]) {d : ℕ}
    (hd : f.natDegree ≤ d) {Λ t : N} (hΛ : Λ ≠ 0) {μ : σ → ℤ} (ι : k →+* N)
    (hι : ∀ a : k, ι a = algebraMap K N (φ a))
    (hres : ∀ y : N, wN y ≤ 1 → ∃ e : k, wN (y - ι e) < 1)
    (hdom : ∀ j ∈ Icc 1 d, wN (tieCoeff f Λ (algebraMap K N (x μ)) t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d, wN (tieCoeff f Λ (algebraMap K N (x μ)) t j) = 1 → ∃ i, j = p ^ i)
    (h1 : wN (tieCoeff f Λ (algebraMap K N (x μ)) t 1) = 1) {J : ℕ} (hJ1 : 1 < J)
    (hJd : J ≤ d) (hJ : wN (tieCoeff f Λ (algebraMap K N (x μ)) t J) = 1) {S : Set N}
    (happrox : ∀ η₀ : Γ₀, η₀ < 1 → ∃ a ∈ S, ∃ δ : Γ₀, (∀ j ∈ Icc 1 d,
      wN ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤
        δ * wN ((hasseDeriv j f).eval t)) ∧
      max δ η₀ * max 1 (wN ((t - a) * Λ⁻¹)) ^ d < 1)
    (hS : ∀ a ∈ S, ∃ A : K, f.eval a = algebraMap K N A) {θ : L} (hθD : θ ∈ D)
    (hθ : θ ^ p - θ = algebraMap N L (f.eval t)) (hμ : 1 ≤ v (x μ))
    (hdist_le : ∀ c : K, v (x μ) ≤ w (algebraMap N L (f.eval t) - algebraMap K L c))
    (hdist_ge : ∀ r : Γ₀, v (x μ) < r →
      ∃ c : K, w (algebraMap N L (f.eval t) - algebraMap K L c) < r) :
    ∃ γ : σ → ℤ, wN ((hasseDeriv J f).eval t) = v (x (p • γ)) := by
  have hΓ : ∀ η : σ → ℤ, η ≠ 0 → ∃ N : ℕ, ∀ γ : σ → ℤ, p ^ N • γ ≠ η := fun η hη =>
    exists_pow_smul_ne_of_ne_zero (Fact.out : p.Prime).one_lt hη
  have hιv : ∀ e : k, e ≠ 0 → wN (ι e) = 1 := fun e he => by
    rw [← hNL, hι, ← IsScalarTower.algebraMap_apply K N L, hL.valuation_algebraMap, hφ e he]
  have hm : algebraMap K N (x μ) ≠ 0 := (_root_.map_ne_zero _).2 (addChar_ne_zero x μ)
  obtain ⟨y, hy⟩ := tie_value_mem_pGroup f hd hΛ hm ι hιv hres hdom hpow h1 hJ1 hJd hJ happrox
    (tieObstruction_of_hahn hB H hL hφ hgen hinj hΓ wN ι hι f t S hS hθD hθ hμ hdist_le
      hdist_ge)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero, Valuation.zero_iff] at hy
    rw [tieCoeff, hy, mul_zero, map_zero] at hJ
    exact zero_ne_one hJ
  obtain ⟨c, hc0, hc⟩ := hL.exists_ne_zero ((_root_.map_ne_zero (algebraMap N L)).2 hy0)
  obtain ⟨γ, hγ⟩ := hgen c hc0
  refine ⟨γ, ?_⟩
  rw [hy, ← hNL, hc, hγ, AddChar.map_nsmul_eq_pow, map_pow]

end Tie

end Singularity
