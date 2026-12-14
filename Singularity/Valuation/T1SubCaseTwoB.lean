/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DominanceOffCases
import Singularity.Valuation.T1OddPart
import Singularity.Valuation.T1CaseOne
import Singularity.Valuation.T1TieValue
import Singularity.Valuation.T2TieOddDistance
import Singularity.Valuation.TaylorDominantIndex
import Singularity.Valuation.ArtinSchreierValue

/-!
# Sub-case 2b of the dominant index theorem for Target T1

This file is part of the Lean proof of Target T1 (milestone S10, issue #509). It proves the hypothesis `Singularity.T1DominanceOffCases.SubCaseTwoB` (Volume 9, Theorem 4.4.4, the proof, Case 2, Sub-case 2b) with no hypothesis. So the hypothesis `Singularity.T1DominanceOffValue.CaseTwoOffValue` holds with no hypothesis.

## The setting

Let `B = k(z)^h` be the henselian monomial base in an algebraically closed field `Ω` of characteristic `p`, let `t = θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. The valuations are multiplicative: a small value is a large additive value. Let `ℓ = w(ϖ)` be the greatest lower bound of the values `w(t - b)` with `b ∈ B`, and let `ℓ` not be a value of `B`. Let `g ∈ B[X]` with `g(t) = ℘(ϑ)`, where `ϑ = θ - c` with `c ∈ L` and `℘(X) = X ^ p - X`. Write `G_j` for the Hasse derivative `g^[j](t)` and `β_j = w(G_j)`. Let `β_j ℓ ^ j ≤ 1` for each `j ≥ 1`, and let `J = p ^ n` with `n ≥ 1`, `β_J ℓ ^ J = 1` and `β_j ℓ ^ j < 1` for each `j > J`. The claim is that `β_J` is the `p`-th power of a value of `B`.

## The proof

Assume that `β_J` is not the `p`-th power of a value of `B`. Each value of `L(θ)` is the value of a Laurent monomial `z ^ m`. The proof uses the work on Target T2 over a union base: `B` is the union base of the Laurent monomials, the finite sums of monomials are dense in `B`, and odd sums have the properties of `Singularity.T2TieOddDistance`.

1. Write `β_J = w(z ^ m₀)`. Then `m₀` is not a `p`-th power, and a residue `c₀ ∈ k` gives `κ₀ = c₀ z ^ m₀` with `w(G_J - κ₀) < β_J`.
2. For `1 ≤ j < J` the weight `β_j ℓ ^ j` is smaller than `1`. If it is `1`, then `w(z ^ a) ^ J = w(z ^ m₀) ^ j` for some `a`, so `a ^ J = m₀ ^ j`, and `p ^ n` divides `j`.
3. The Taylor formula at a point `b₁ ∈ B` near `t` gives `w(g(t) - g(b₁) - κ₀ (t - b₁) ^ J) ≤ 1`.
4. Take a finite sum `P₁` near `g(b₁)`, and an odd sum `F` with `P₁ - ℘(E) - F` small for some `E ∈ B` (`Singularity.T2TieOddDistance.exists_reduction`). For each `b ∈ B` the odd product `κ₀ Q ^ p` with a finite sum `Q` near `(b - b₁) ^ (p ^ (n - 1))` gives `w(F + κ₀ (t - b₁) ^ J) ≤ β_J w(t - b) ^ J`. Otherwise `℘(ϑ - E)` has the value of a nonzero odd sum, and this value is larger than `1`. That is not possible, because then it is `w(ϑ - E) ^ p`, the `p`-th power of a value of a monomial. The infimum of the right side is `1`, so `w(F + κ₀ (t - b₁) ^ J) ≤ 1`.
5. Multiply by `κ₁ = κ₀⁻¹`: `w((t - b₁) ^ J + κ₁ F) ≤ ℓ ^ J`. Split `-κ₁ F` into a `p`-th power and an odd sum (`Singularity.T2TieOddDistance.exists_pow_add_isOdd`) `n` times. Each time the two parts have different values. This gives `T ∈ B` with `w(t - b₁ - T) ≤ ℓ`, which is false because `ℓ` is not attained.

This proof is simpler than the proof in the handbook. It does not use the Hahn field, the normal form of Lemma 4.4.3, Corollary 4.2.37 or a best approximation. It does not use the minimality of `J`.

## Main results

* `exists_valuation_eq_pow`: the core of Sub-case 2b over a union base.
* `dvd_of_pow_eq_pow`: if `m ∈ ℤ ^ r` is not a `p`-th power and `p ^ n a = j m`, then `p ^ n` divides `j`.
* `subCaseTwoB_holds`: the hypothesis `SubCaseTwoB p r` holds.
* `caseTwoOffValue_holds`: the hypothesis `Singularity.T1DominanceOffValue.CaseTwoOffValue p r` holds.
* `dominanceOffValue_of_caseOne`: `CaseOneDichotomy p r` implies `Singularity.T1DefectStep.DominanceOffValue p r`.
* `dominanceOffValue_of_caseOne_cases`: `CaseOneIrrational p r` and `CaseOneRational p r` imply `DominanceOffValue p r`.

## What is not proved

* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.
* The hypothesis `Singularity.T1DominanceOffValue.CaseOneDichotomy` is not proved here. Its two cases `Singularity.T1CaseOne.CaseOneIrrational` and `Singularity.T1CaseOne.CaseOneRational` are not proved.

## References

* The handbook, Volume 9, Theorem 4.4.4, the proof, Case 2, Sub-case 2b, with Lemma 4.4.3, Lemma 5.3.1 and Lemma 5.3.2.
-/

open Polynomial IntermediateField

namespace Singularity.T1SubCaseTwoB

open T1DescentAssembly T1DefectStep T1DominanceAtValue T1DominanceOffValue T1DominanceOffCases
  T1OddPart T2Assembly T2SupportSequence

universe u

/-! ### Thresholds for the values near the greatest lower bound -/

section Threshold

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}

/-- **A threshold above `ℓ`.** Let `ℓ < M` and `x ℓ ^ j < 1`. Then some `c` with `ℓ < c ≤ M` has `x s ^ j < 1` for each `s < c`. -/
theorem exists_threshold {ℓ M x : W.ValueGroup} {j : ℕ} (hM : ℓ < M) (hx : x * ℓ ^ j < 1) :
    ∃ c : W.ValueGroup, ℓ < c ∧ c ≤ M ∧ ∀ s, s < c → x * s ^ j < 1 := by
  by_cases hj : j = 0
  · subst hj
    exact ⟨M, hM, le_rfl, fun s _ => by rw [pow_zero] at hx ⊢; exact hx⟩
  by_cases hx0 : x = 0
  · exact ⟨M, hM, le_rfl, fun s _ => by rw [hx0, zero_mul]; exact zero_lt_one⟩
  obtain ⟨ω, hω⟩ := W.valuation_surjective x⁻¹
  obtain ⟨ω', hω'⟩ := IsAlgClosed.exists_pow_nat_eq ω (Nat.pos_of_ne_zero hj)
  have hy : W.valuation ω' ^ j = x⁻¹ := by rw [← map_pow, hω', hω]
  have hxpos : 0 < x := zero_lt_iff.2 hx0
  have hℓy : ℓ < W.valuation ω' := by
    refine lt_of_pow_lt_pow_left₀ j zero_le ?_
    calc ℓ ^ j = x⁻¹ * (x * ℓ ^ j) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      _ < x⁻¹ * 1 := mul_lt_mul_of_pos_left hx (zero_lt_iff.2 (inv_ne_zero hx0))
      _ = W.valuation ω' ^ j := by rw [mul_one, hy]
  refine ⟨min (W.valuation ω') M, lt_min hℓy hM, min_le_right _ _, fun s hs => ?_⟩
  have hs' : s ^ j < W.valuation ω' ^ j :=
    pow_lt_pow_left₀ (hs.trans_le (min_le_left _ _)) zero_le hj
  calc x * s ^ j < x * W.valuation ω' ^ j := mul_lt_mul_of_pos_left hs' hxpos
    _ = 1 := by rw [hy, mul_inv_cancel₀ hx0]

/-- **A common threshold** for finitely many weights. -/
theorem exists_threshold_finset {ℓ M : W.ValueGroup} (hM : ℓ < M) (s : Finset ℕ)
    (x : ℕ → W.ValueGroup) (hx : ∀ j ∈ s, x j * ℓ ^ j < 1) :
    ∃ c : W.ValueGroup, ℓ < c ∧ c ≤ M ∧ ∀ j ∈ s, ∀ σ, σ < c → x j * σ ^ j < 1 := by
  classical
  revert hx
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨M, hM, le_rfl, fun j hj => by simp at hj⟩
  | insert a s _ ih =>
    intro hx
    obtain ⟨c₁, h1, h2, h3⟩ := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_threshold h1 (hx a (Finset.mem_insert_self a s))
    refine ⟨c, hc1, hc2.trans h2, fun j hj σ hσ => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hc3 σ hσ
    · exact h3 j hj σ (hσ.trans_le hc2)

end Threshold

/-! ### Odd sums and the descent by `p`-th powers -/

section Descent

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {G : Type*} [CommGroup G] {φ : G →* Ωˣ} {p : ℕ}

/-- An element of the union base is near a finite sum of monomials. -/
theorem exists_eval_sub_lt
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω)) {b y : Ω}
    (hb : b ∈ unionBase k W φ) (hy : y ≠ 0) :
    ∃ d : G →₀ k, W.valuation (b - MonomialSum.eval φ d) < W.valuation y := by
  obtain ⟨z, hz, hlt⟩ := exists_valuation_sub_lt_of_mem_unionBase harch hk hinj hb hy
  obtain ⟨d, rfl⟩ := MonomialSum.exists_eq_eval φ hz
  exact ⟨d, hlt⟩

variable [Fact p.Prime] [CharP Ω p]

/-- **The descent by `p`-th powers** (Volume 9, Lemma 5.3.1 of the handbook, used `i` times). Let `E` be a field that contains the union base `B`, and let each nonzero value of `E` be the value of a monomial. Let `x ∈ E` and `P ∈ B` with `w(x ^ (p ^ i) - P) ≤ w(ϖ) ^ (p ^ i)`. Then some `T ∈ B` has `w(x - T) ≤ w(ϖ)`. Each step splits a finite sum near `P` into a `p`-th power and an odd sum. The two parts have different values. -/
theorem exists_sub_le_of_pow_sub_le
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω))
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c) {E : IntermediateField k Ω}
    (hBE : unionBase k W φ ≤ E)
    (hval : ∀ u ∈ E, u ≠ 0 → ∃ m : G, W.valuation u = W.valuation (φ m : Ω)) {ϖ : Ω}
    (hϖ : ϖ ≠ 0) (i : ℕ) :
    ∀ x ∈ E, ∀ P ∈ unionBase k W φ, W.valuation (x ^ (p ^ i) - P) ≤ W.valuation ϖ ^ (p ^ i) →
      ∃ T ∈ unionBase k W φ, W.valuation (x - T) ≤ W.valuation ϖ := by
  have hp : p.Prime := Fact.out
  induction i with
  | zero =>
    intro x _ P hP h
    rw [pow_zero, pow_one, pow_one] at h
    exact ⟨P, hP, h⟩
  | succ i ih =>
    intro x hx P hP h
    obtain ⟨d, hd⟩ := exists_eval_sub_lt harch hk hinj hP (pow_ne_zero (p ^ (i + 1)) hϖ)
    rw [map_pow] at hd
    obtain ⟨T', hT', O, hO, hsplit⟩ := T2TieOddDistance.exists_pow_add_isOdd (W := W) hroot d
    have hy : x ^ (p ^ i) - T' ∈ E := sub_mem (pow_mem hx _) (hBE hT')
    have hyO : (x ^ (p ^ i) - T') ^ p - O =
        (x ^ (p ^ (i + 1)) - P) + (P - MonomialSum.eval φ d) := by
      rw [hsplit, sub_pow_char, pow_succ, pow_mul]
      ring
    have hbound : W.valuation ((x ^ (p ^ i) - T') ^ p - O) ≤ W.valuation ϖ ^ (p ^ (i + 1)) := by
      rw [hyO]
      exact (Valuation.map_add _ _ _).trans (max_le h hd.le)
    have hle : W.valuation ((x ^ (p ^ i) - T') ^ p) ≤ W.valuation ϖ ^ (p ^ (i + 1)) := by
      by_contra hgt
      push Not at hgt
      rcases lt_trichotomy (W.valuation O) (W.valuation ((x ^ (p ^ i) - T') ^ p)) with h1 | h1 | h1
      · have h2 : W.valuation ((x ^ (p ^ i) - T') ^ p - O) =
            W.valuation ((x ^ (p ^ i) - T') ^ p) := by
          refine Valuation.map_eq_of_sub_lt _ ?_
          rw [show (x ^ (p ^ i) - T') ^ p - O - (x ^ (p ^ i) - T') ^ p = -O by ring,
            Valuation.map_neg]
          exact h1
        exact absurd (h2 ▸ hbound) (not_le.2 hgt)
      · have hO0 : O ≠ 0 := by
          intro h0
          rw [h0, map_zero] at h1
          exact absurd (h1 ▸ hgt) (not_lt.2 zero_le)
        have hy0 : x ^ (p ^ i) - T' ≠ 0 := by
          intro h0
          rw [h0, zero_pow hp.ne_zero, map_zero] at h1
          exact hO0 ((W.valuation.zero_iff).1 h1)
        obtain ⟨m, hm⟩ := hval _ hy hy0
        exact T2TieOddDistance.valuation_ne_pow_of_isOdd harch hk hinj hO hO0 (mem_unionBase φ m)
          (by rw [h1, map_pow, hm])
      · have h2 : W.valuation ((x ^ (p ^ i) - T') ^ p - O) = W.valuation O := by
          rw [← Valuation.map_neg W.valuation O]
          refine Valuation.map_eq_of_sub_lt _ ?_
          rw [show (x ^ (p ^ i) - T') ^ p - O - -O = (x ^ (p ^ i) - T') ^ p by ring,
            Valuation.map_neg]
          exact h1
        exact absurd (h2 ▸ hbound) (not_le.2 (hgt.trans h1))
    have hle' : W.valuation (x ^ (p ^ i) - T') ≤ W.valuation ϖ ^ (p ^ i) := by
      refine le_of_pow_le_pow_left₀ hp.ne_zero zero_le ?_
      rw [← map_pow, ← pow_mul, ← pow_succ]
      exact hle
    exact ih x hx T' hT' hle'

end Descent

/-! ### The core of Sub-case 2b over a union base -/

section Core

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {G : Type*} [CommGroup G] {φ : G →* Ωˣ} {p : ℕ} [Fact p.Prime]
  [CharP Ω p]

/-- **Sub-case 2b over a union base** (Volume 9, Theorem 4.4.4, the proof, Case 2, Sub-case 2b). Let `B` be the union base of `φ`, and let `E ⊇ B` be a field whose nonzero values are values of `B`. Let `t, ϑ ∈ E`, let `ℓ = w(ϖ)` be a strict lower bound of the values `w(t - b)` with `b ∈ B` that is their greatest lower bound. Let `f ∈ Ω[X]` map `B` into `B`, with `f(t) = ϑ ^ p - ϑ` and with the Hasse derivatives `G_j = f^[j](t)` in `E`. Let `w(G_j) ℓ ^ j ≤ 1` for `j ≥ 1`, with equality at `J = p ^ n`, `n ≥ 1`, and with a strict inequality for `j > J`. Then `w(G_J)` is the `p`-th power of a value of `B`. The hypothesis `hG` says that `a ^ J = m ^ j` with `m` not a `p`-th power implies that `J` divides `j`. The proof is in the module docstring. -/
theorem exists_valuation_eq_pow {n : ℕ}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω))
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hres : ∀ y : Ω, W.valuation y = 1 → ∃ c : k, W.valuation (y - algebraMap k Ω c) < 1)
    (hG : ∀ (a m : G) (j : ℕ), (∀ v : G, m ≠ v ^ p) → a ^ (p ^ n) = m ^ j → p ^ n ∣ j)
    {E : IntermediateField k Ω} (hBE : unionBase k W φ ≤ E)
    (hval : ∀ u ∈ E, u ≠ 0 → ∃ c ∈ unionBase k W φ, W.valuation u = W.valuation c)
    {t ϑ : Ω} (ht : t ∈ E) (hϑ : ϑ ∈ E) {ϖ : Ω} (hϖ : ϖ ≠ 0)
    (hlow : ∀ b ∈ unionBase k W φ, W.valuation ϖ < W.valuation (t - b))
    (hglb : ∀ M, W.valuation ϖ < M → ∃ b ∈ unionBase k W φ, W.valuation (t - b) < M)
    (f : Polynomial Ω) (hfB : ∀ b ∈ unionBase k W φ, f.eval b ∈ unionBase k W φ)
    (hfE : ∀ j, (hasseDeriv j f).eval t ∈ E) (hf : f.eval t = ϑ ^ p - ϑ) (hn : 1 ≤ n)
    (hle : ∀ j, 1 ≤ j → W.valuation ((hasseDeriv j f).eval t) * W.valuation ϖ ^ j ≤ 1)
    (heq : W.valuation ((hasseDeriv (p ^ n) f).eval t) * W.valuation ϖ ^ (p ^ n) = 1)
    (hlt : ∀ j, p ^ n < j → W.valuation ((hasseDeriv j f).eval t) * W.valuation ϖ ^ j < 1) :
    ∃ c ∈ unionBase k W φ, W.valuation ((hasseDeriv (p ^ n) f).eval t) = W.valuation c ^ p := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℕ → Ω, ∀ j, (hasseDeriv j f).eval t = Gf j := ⟨_, fun _ => rfl⟩
  simp only [hGf] at hfE hle heq hlt ⊢
  obtain ⟨J, hJ⟩ : ∃ J, J = p ^ n := ⟨_, rfl⟩
  rw [← hJ] at hG heq hlt ⊢
  set B := unionBase k W φ with hB
  set ℓ := W.valuation ϖ with hℓ
  set N := f.natDegree with hN
  have hℓ0 : ℓ ≠ 0 := (W.valuation.ne_zero_iff).2 hϖ
  have hβ0 : W.valuation (Gf J) ≠ 0 := fun h => by
    rw [h, zero_mul] at heq
    exact zero_ne_one heq
  have hGJ0 : Gf J ≠ 0 := fun h => hβ0 (by rw [h, map_zero])
  have hJ1 : 1 ≤ J := hJ ▸ Nat.one_le_pow _ _ hp.pos
  have hJq : J = p ^ (n - 1) * p := by rw [hJ, ← pow_succ, Nat.sub_add_cancel hn]
  by_contra hcon
  push Not at hcon
  -- The values of `E` are values of monomials.
  have hvalφ : ∀ u ∈ E, u ≠ 0 → ∃ m : G, W.valuation u = W.valuation (φ m : Ω) := by
    intro u hu hu0
    obtain ⟨c, hc, hcu⟩ := hval u hu hu0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hcu
      exact hu0 ((W.valuation.zero_iff).1 hcu)
    obtain ⟨-, m, -, hm, -⟩ :=
      T2TieOddDistance.exists_monomial_valuation_sub_lt harch hk hinj hc hc0
    exact ⟨m, hcu.trans hm.symm⟩
  -- Step 1: the monomial `κ₀ = c₀ x ^ m₀`.
  obtain ⟨m₀, hm₀⟩ := hvalφ _ (hfE J) hGJ0
  have hm₀odd : ∀ v : G, m₀ ≠ v ^ p := by
    rintro v rfl
    apply hcon _ (mem_unionBase (k := k) (W := W) φ v)
    rw [hm₀, map_pow φ, Units.val_pow_eq_pow_val, map_pow]
  have hu : ((φ m₀⁻¹ : Ωˣ) : Ω) * (φ m₀ : Ω) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hy1 : W.valuation (Gf J * (φ m₀⁻¹ : Ω)) = 1 := by
    rw [map_mul, hm₀, mul_comm, ← map_mul, hu, map_one]
  obtain ⟨c₀, hc₀⟩ := hres _ hy1
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hy1] at hc₀
    exact lt_irrefl _ hc₀
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : Ω, κ₀ = algebraMap k Ω c₀ * (φ m₀ : Ω) := ⟨_, rfl⟩
  have hκ₀ : W.valuation κ₀ = W.valuation (Gf J) := by
    rw [hκ₀def, map_mul, hk c₀ hc₀0, one_mul, hm₀]
  have hδ : W.valuation (Gf J - κ₀) < W.valuation (Gf J) := by
    have h : Gf J - κ₀ = (Gf J * (φ m₀⁻¹ : Ω) - algebraMap k Ω c₀) * (φ m₀ : Ω) := by
      rw [hκ₀def]
      linear_combination (-Gf J) * hu
    rw [h, map_mul, ← hm₀]
    calc _ < 1 * W.valuation (Gf J) := mul_lt_mul_of_pos_right hc₀ (zero_lt_iff.2 hβ0)
      _ = _ := one_mul _
  -- Step 2: the weights at the indices `j ≠ J`.
  have hA : ∀ j, 1 ≤ j → j ≠ J → W.valuation (Gf j) * ℓ ^ j < 1 := by
    intro j hj1 hjJ
    rcases lt_or_gt_of_ne hjJ with hjlt | hjgt
    · refine lt_of_le_of_ne (hle j hj1) fun h1 => ?_
      have hGj0 : Gf j ≠ 0 := by
        intro h
        rw [h, map_zero, zero_mul] at h1
        exact zero_ne_one h1
      obtain ⟨a, ha⟩ := hvalφ _ (hfE j) hGj0
      rw [ha] at h1
      have heq' : W.valuation (φ m₀ : Ω) * ℓ ^ J = 1 := by rw [← hm₀]; exact heq
      have e1 : W.valuation (φ a : Ω) ^ J * ℓ ^ (j * J) = 1 := by
        rw [pow_mul, ← mul_pow, h1, one_pow]
      have e2 : W.valuation (φ m₀ : Ω) ^ j * ℓ ^ (j * J) = 1 := by
        rw [mul_comm j J, pow_mul, ← mul_pow, heq', one_pow]
      have hpow := mul_right_cancel₀ (pow_ne_zero _ hℓ0) (e1.trans e2.symm)
      have haJ : a ^ J = m₀ ^ j := hinj (by
        simp only [map_pow, Units.val_pow_eq_pow_val]
        exact hpow)
      exact absurd (Nat.le_of_dvd (by omega) (hG a m₀ j hm₀odd haJ)) (not_le.2 hjlt)
    · exact hlt j hjgt
  have hJN : J ≤ N := by
    by_contra h
    push Not at h
    apply hGJ0
    rw [← hGf J, hasseDeriv_eq_zero_of_lt_natDegree f J h, eval_zero]
  -- Step 3: the point `b₁` and the Taylor formula.
  obtain ⟨c₁, hc₁ℓ, -, hc₁⟩ := exists_threshold_finset (hlow 0 (zero_mem _))
    ((Finset.Icc 1 N).erase J) (fun j => W.valuation (Gf j))
    (fun j hj => hA j (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hj)).1
      (Finset.ne_of_mem_erase hj))
  have hJx : W.valuation (Gf J - κ₀) * ℓ ^ J < 1 := by
    rw [← heq]
    exact mul_lt_mul_of_pos_right hδ (pow_pos (zero_lt_iff.2 hℓ0) J)
  obtain ⟨c, hcℓ, hcc₁, hc⟩ := exists_threshold hc₁ℓ hJx
  obtain ⟨b₁, hb₁, hb₁c⟩ := hglb c hcℓ
  have hR1 : W.valuation (f.eval t - f.eval b₁ - κ₀ * (t - b₁) ^ J) ≤ 1 := by
    have e := eval_sub_eval_eq_sum_hasseDeriv f (le_refl N) t b₁
    simp only [hGf] at e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.2 ⟨hJ1, hJN⟩)] at e
    have hneg : (b₁ - t) ^ J = -(t - b₁) ^ J := by
      rw [hJ, sub_pow_char_pow, sub_pow_char_pow]
      ring
    have h : f.eval t - f.eval b₁ - κ₀ * (t - b₁) ^ J = (Gf J - κ₀) * (t - b₁) ^ J -
        ∑ j ∈ (Finset.Icc 1 N).erase J, Gf j * (b₁ - t) ^ j := by
      linear_combination (-1 : Ω) * e - Gf J * hneg
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      exact (hc _ hb₁c).le
    · refine Valuation.map_sum_le _ fun j hj => ?_
      rw [map_mul, map_pow, Valuation.map_sub_swap]
      exact (hc₁ j hj _ (hb₁c.trans_le hcc₁)).le
  -- Step 4: a finite sum near `f(b₁)` and its odd part `F`.
  obtain ⟨d₁, hd₁⟩ := exists_eval_sub_lt harch hk hinj (hfB b₁ hb₁) one_ne_zero
  rw [map_one] at hd₁
  obtain ⟨F, hFodd, hFred⟩ := T2TieOddDistance.exists_reduction (φ := φ) harch hk hroot d₁
  have hFB : F ∈ B := by
    obtain ⟨dF, rfl, -⟩ := hFodd
    exact T2TieOddDistance.eval_mem_unionBase dF
  have key : ∀ b ∈ B, W.valuation (F + κ₀ * (t - b₁) ^ J) ≤
      W.valuation (Gf J) * W.valuation (t - b) ^ J := by
    intro b hb
    have hγ1 : 1 < W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      rw [← heq]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hlow b hb) zero_le (by omega))
        (zero_lt_iff.2 hβ0)
    obtain ⟨dQ, hdQ⟩ := exists_eval_sub_lt harch hk hinj (pow_mem (sub_mem hb hb₁) (p ^ (n - 1)))
      (pow_ne_zero (p ^ (n - 1)) hϖ)
    rw [map_pow] at hdQ
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = MonomialSum.eval φ dQ := ⟨_, rfl⟩
    rw [← hQ] at hdQ
    obtain ⟨E₀, hE₀, hE₀lt⟩ := hFred _ hγ1
    have hO : T2TieOddDistance.IsOdd k φ p (F + κ₀ * Q ^ p) := by
      refine hFodd.add ?_
      rw [hκ₀def, hQ]
      exact T2TieOddDistance.isOdd_mul_pow hm₀odd c₀ dQ
    have h1 : (t - b₁) ^ (p ^ (n - 1)) =
        (t - b) ^ (p ^ (n - 1)) + ((b - b₁) ^ (p ^ (n - 1)) - Q) + Q := by
      rw [show t - b₁ = (t - b) + (b - b₁) by ring, add_pow_char_pow]
      ring
    have hT : (t - b₁) ^ J = ((t - b) ^ (p ^ (n - 1))) ^ p +
        ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p + Q ^ p := by
      rw [hJq, pow_mul, h1, add_pow_char, add_pow_char]
    have h4 : W.valuation (κ₀ * ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p) <
        W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      rw [map_mul, map_pow, hκ₀]
      calc W.valuation (Gf J) * W.valuation ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p
          < W.valuation (Gf J) * (ℓ ^ (p ^ (n - 1))) ^ p :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hdQ zero_le hp.ne_zero)
              (zero_lt_iff.2 hβ0)
        _ = 1 := by rw [← pow_mul, ← hJq, heq]
        _ < _ := hγ1
    have hmain : W.valuation (κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p) =
        W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      rw [map_mul, hκ₀, map_pow, map_pow, ← pow_mul, ← hJq]
    obtain ⟨S, hS⟩ : ∃ S : Ω, S = (f.eval t - f.eval b₁ - κ₀ * (t - b₁) ^ J) +
        (f.eval b₁ - MonomialSum.eval φ d₁) + (MonomialSum.eval φ d₁ - (E₀ ^ p - E₀) - F) +
        κ₀ * ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p := ⟨_, rfl⟩
    have hSlt : W.valuation S < W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      rw [hS]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
        (hR1.trans_lt hγ1) (hd₁.trans hγ1)) hE₀lt) h4
    have hX : (ϑ - E₀) ^ p - (ϑ - E₀) =
        (F + κ₀ * Q ^ p) + (κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p + S) := by
      rw [sub_pow_char, hS]
      linear_combination (-1 : Ω) * hf + κ₀ * hT
    have hOle : W.valuation (F + κ₀ * Q ^ p) ≤ W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      by_contra hgt
      push Not at hgt
      have hrest : W.valuation (κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p + S) <
          W.valuation (F + κ₀ * Q ^ p) :=
        (Valuation.map_add _ _ _).trans_lt (max_lt (hmain.le.trans_lt hgt) (hSlt.trans hgt))
      have hwp : W.valuation ((ϑ - E₀) ^ p - (ϑ - E₀)) = W.valuation (F + κ₀ * Q ^ p) := by
        rw [hX]
        exact Valuation.map_add_eq_of_lt_left _ hrest
      have hO0 : F + κ₀ * Q ^ p ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hgt
        exact not_lt.2 zero_le hgt
      have h1' : 1 < W.valuation ((ϑ - E₀) ^ p - (ϑ - E₀)) := by
        rw [hwp]
        exact hγ1.trans hgt
      have hpowv := valuation_pow_eq_of_one_lt_valuation_pow_sub_self W.valuation hp.two_le h1'
      have hX0 : ϑ - E₀ ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero, sub_zero, map_zero] at h1'
        exact not_lt.2 zero_le h1'
      obtain ⟨v, hv⟩ := hvalφ _ (sub_mem hϑ (hBE hE₀)) hX0
      apply T2TieOddDistance.valuation_ne_pow_of_isOdd harch hk hinj hO hO0 (mem_unionBase φ v)
      rw [← hwp, ← hpowv, hv]
    have hfin : F + κ₀ * (t - b₁) ^ J = (F + κ₀ * Q ^ p) + κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p +
        κ₀ * ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p := by
      rw [hT]
      ring
    rw [hfin]
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le hOle hmain.le)) h4.le)
  -- The infimum of the right side of `key` is `1`.
  have hY : W.valuation (F + κ₀ * (t - b₁) ^ J) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨Y, hYdef⟩ : ∃ Y, Y = W.valuation (F + κ₀ * (t - b₁) ^ J) := ⟨_, rfl⟩
    rw [← hYdef] at hgt key
    have hY0 : Y ≠ 0 := (zero_lt_one.trans hgt).ne'
    obtain ⟨c', hc'ℓ, -, hc'⟩ := exists_threshold (x := W.valuation (Gf J) * Y⁻¹) (j := J)
      (hlow 0 (zero_mem _)) (by
        rw [mul_right_comm, heq, one_mul]
        exact inv_lt_one_of_one_lt₀ hgt)
    obtain ⟨b, hb, hbc⟩ := hglb c' hc'ℓ
    have h2 : W.valuation (Gf J) * W.valuation (t - b) ^ J < Y :=
      calc W.valuation (Gf J) * W.valuation (t - b) ^ J
          = W.valuation (Gf J) * Y⁻¹ * W.valuation (t - b) ^ J * Y := by
            rw [mul_right_comm (W.valuation (Gf J)) Y⁻¹, mul_assoc _ Y⁻¹, inv_mul_cancel₀ hY0,
              mul_one]
        _ < 1 * Y := mul_lt_mul_of_pos_right (hc' _ hbc) (zero_lt_iff.2 hY0)
        _ = Y := one_mul Y
    exact absurd (key b hb) (not_le.2 h2)
  -- Step 5: multiply by `κ₁ = κ₀⁻¹` and descend.
  obtain ⟨κ₁, hκ₁def⟩ : ∃ κ₁ : Ω, κ₁ = algebraMap k Ω c₀⁻¹ * (φ m₀⁻¹ : Ω) := ⟨_, rfl⟩
  have hκκ : κ₁ * κ₀ = 1 := by
    rw [hκ₁def, hκ₀def, show algebraMap k Ω c₀⁻¹ * (φ m₀⁻¹ : Ω) * (algebraMap k Ω c₀ * φ m₀) =
      algebraMap k Ω (c₀⁻¹ * c₀) * ((φ m₀⁻¹ : Ω) * φ m₀) by rw [map_mul]; ring,
      inv_mul_cancel₀ hc₀0, map_one, hu, one_mul]
  have hκ₁B : κ₁ ∈ B := by
    rw [hκ₁def]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mem_unionBase φ _)
  have hκ₁v : W.valuation κ₁ = ℓ ^ J := by
    have h1 : W.valuation κ₁ * W.valuation (Gf J) = 1 := by rw [← hκ₀, ← map_mul, hκκ, map_one]
    have h2 : ℓ ^ J * W.valuation (Gf J) = 1 := by rw [mul_comm]; exact heq
    exact mul_right_cancel₀ hβ0 (h1.trans h2.symm)
  have hdesc : W.valuation ((t - b₁) ^ (p ^ n) - -(κ₁ * F)) ≤ ℓ ^ (p ^ n) := by
    rw [← hJ, show (t - b₁) ^ J - -(κ₁ * F) = κ₁ * (F + κ₀ * (t - b₁) ^ J) by
      linear_combination (-(t - b₁) ^ J) * hκκ, map_mul, hκ₁v]
    exact mul_le_of_le_one_right' hY
  obtain ⟨T, hT, hle'⟩ := exists_sub_le_of_pow_sub_le harch hk hinj hroot hBE hvalφ hϖ n
    (t - b₁) (sub_mem ht (hBE hb₁)) _ (neg_mem (mul_mem hκ₁B hFB)) hdesc
  have h := hlow (b₁ + T) (add_mem hb₁ hT)
  rw [show t - (b₁ + T) = t - b₁ - T by ring] at h
  exact absurd hle' (not_le.2 h)

end Core

/-! ### Divisibility in `ℤ ^ r` -/

section Monomials

variable {r : ℕ}

/-- **Divisibility in `ℤ ^ r`.** If `m` is not a `p`-th power and `a ^ (p ^ n) = m ^ j`, then `p ^ n` divides `j`. -/
theorem dvd_of_pow_eq_pow {p n : ℕ} (hp : p.Prime) {a m : Multiplicative (Fin r → ℤ)} {j : ℕ}
    (hm : ∀ v, m ≠ v ^ p) (h : a ^ (p ^ n) = m ^ j) : p ^ n ∣ j := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬ (p : ℤ) ∣ Multiplicative.toAdd m i := by
    by_contra hall
    push Not at hall
    apply hm (Multiplicative.ofAdd fun i => Multiplicative.toAdd m i / p)
    apply Multiplicative.toAdd.injective
    funext i
    simp only [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul]
    exact (Int.mul_ediv_cancel' (hall i)).symm
  have h2 := congrArg (fun x : Multiplicative (Fin r → ℤ) => Multiplicative.toAdd x i) h
  simp only [toAdd_pow, Pi.smul_apply, nsmul_eq_mul] at h2
  push_cast at h2
  have hcop : IsCoprime ((p : ℤ) ^ n) (Multiplicative.toAdd m i) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 hi).pow_left
  have hdvd : (p : ℤ) ^ n ∣ (j : ℤ) * Multiplicative.toAdd m i := ⟨_, h2.symm⟩
  exact_mod_cast hcop.dvd_of_dvd_mul_right hdvd

end Monomials

/-! ### Sub-case 2b over the T1 base -/

section T1

-- The base `B = k(z)^h` in the proof of `subCaseTwoB_holds`.
set_option hygiene false in
local notation "𝔹" => henselization W.valuation (adjoin k (Set.range z))

/-- **Sub-case 2b holds** (Volume 9, Theorem 4.4.4, the proof, Case 2, Sub-case 2b). Off the values, let `ℓ = w(ϖ)` be the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`, let `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L`, let `β_j ℓ ^ j ≤ 1` for each `j ≥ 1`, and let `J = p ^ (e + 1)` have `β_J ℓ ^ J = 1` and `β_j ℓ ^ j < 1` for each `j > J`. Then `β_J` is the `p`-th power of a value of `B`. The proof is `exists_valuation_eq_pow` for the union base of the Laurent monomials. -/
theorem subCaseTwoB_holds (p r : ℕ) : SubCaseTwoB.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hoff ϖ hϖ0 hglb c hc g hg J _
    hJe hle heq hlt
  classical
  have hp : p.Prime := prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hBL : 𝔹 ≤ L := base_le_of_isCoordinate hC
  have hz0 : ∀ i, z i ≠ 0 := (T1DominanceInputs.algebraicIndependent_of_isCoordinate hC).ne_zero
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc =>
    valuation_algebraMap_eq_one_of_isT1Setting hS hc
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun e y he hy =>
    exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy
  have hU := unionBase_monomialHom (k := k) W hz0
  have hLE : L ≤ L ⊔ adjoin k {θ} := le_sup_left
  obtain ⟨e, rfl⟩ := hJe
  have hGf : ∀ j, (hasseDeriv j (g.map (algebraMap 𝔹 Ω))).eval θ₀ = aeval θ₀ (hasseDeriv j g) :=
    fun j => by rw [hasseDeriv_map, eval_map_algebraMap]
  -- The greatest lower bound is not attained.
  have hlow : ∀ b ∈ 𝔹, W.valuation ϖ < W.valuation (θ₀ - b) := by
    intro b hb
    refine lt_of_le_of_ne (hglb.1 ⟨⟨b, hb⟩, rfl⟩) fun h => ?_
    have hne : θ₀ - b ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact hϖ0 ((W.valuation.zero_iff).1 h)
    obtain ⟨y₀, hy₀, hy⟩ := hC.value _ (sub_mem hC.mem (hBL hb)) hne
    have hy0 : y₀ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact hne ((W.valuation.zero_iff).1 hy)
    exact hoff y₀ hy₀ hy0 (by rw [← hy, ← h]; exact hglb)
  have hglb' : ∀ M, W.valuation ϖ < M → ∃ b ∈ 𝔹, W.valuation (θ₀ - b) < M := by
    intro M hM
    by_contra hno
    push Not at hno
    exact absurd (hglb.2 (by rintro _ ⟨b, rfl⟩; exact hno b b.2)) (not_le.2 hM)
  obtain ⟨b, hb, hbv⟩ := exists_valuation_eq_pow (k := k) (W := W) (φ := monomialHom z hz0)
    (p := p) (n := e + 1) harch hk (injective_valuation_monomialHom hz hz0)
    (fun c => IsAlgClosed.exists_pow_nat_eq c hp.pos)
    (fun y hy => T1TieValue.exists_valuation_sub_lt_one_of_isT1Setting hS hy.le)
    (fun _ _ _ hm h => dvd_of_pow_eq_pow hp hm h) (E := L ⊔ adjoin k {θ})
    (by rw [hU]; exact hBL.trans hLE)
    (fun u hu hu0 => by
      obtain ⟨b, hb, hbu⟩ := value_of_isDefectStep hC hD u hu hu0
      exact ⟨b, by rw [hU]; exact hb, hbu⟩)
    (hLE hC.mem) (sub_mem (le_sup_right (a := L) (mem_adjoin_simple_self k θ)) (hLE hc)) hϖ0
    (fun b hb => hlow b (by rwa [hU] at hb))
    (fun M hM => by
      obtain ⟨b, hb, h⟩ := hglb' M hM
      exact ⟨b, by rw [hU]; exact hb, h⟩)
    (g.map (algebraMap 𝔹 Ω))
    (fun b hb => by
      rw [hU] at hb ⊢
      rw [eval_map_algebraMap, show b = algebraMap 𝔹 Ω ⟨b, hb⟩ from rfl,
        aeval_algebraMap_apply_eq_algebraMap_eval]
      exact (g.eval ⟨b, hb⟩).2)
    (fun j => by rw [hGf]; exact hLE (aeval_mem_of_isCoordinate hC _))
    (by rw [eval_map_algebraMap]; exact hg) (by omega)
    (fun j hj => by rw [hGf]; exact hle j hj) (by rw [hGf]; exact heq)
    (fun j hj => by rw [hGf]; exact hlt j hj)
  exact ⟨b, by rw [← hU]; exact hb, by rw [← hGf]; exact hbv⟩

/-- **Case 2 off the values holds** (Volume 9, Theorem 4.4.4, the proof, Case 2). The hypothesis `Singularity.T1DominanceOffValue.CaseTwoOffValue p r` holds. -/
theorem caseTwoOffValue_holds (p r : ℕ) : CaseTwoOffValue.{u} p r :=
  caseTwoOffValue_of_subCaseTwoB (subCaseTwoB_holds p r)

/-- **The dominant index theorem off the values from Case 1** (Volume 9, Theorem 4.4.4). `CaseOneDichotomy p r` implies `Singularity.T1DefectStep.DominanceOffValue p r`. -/
theorem dominanceOffValue_of_caseOne {p r : ℕ} (h₁ : CaseOneDichotomy.{u} p r) :
    DominanceOffValue.{u} p r :=
  dominanceOffValue_of_caseOne_of_subCaseTwoB h₁ (subCaseTwoB_holds p r)

/-- **The dominant index theorem off the values from the two cases of Case 1.** `CaseOneIrrational p r` and `CaseOneRational p r` of `Singularity.T1CaseOne` imply `Singularity.T1DefectStep.DominanceOffValue p r`. -/
theorem dominanceOffValue_of_caseOne_cases {p r : ℕ} (hI : T1CaseOne.CaseOneIrrational.{u} p r)
    (hR : T1CaseOne.CaseOneRational.{u} p r) : DominanceOffValue.{u} p r :=
  T1CaseOne.dominanceOffValue_of_caseOne_cases hI hR (subCaseTwoB_holds p r)

end T1

end Singularity.T1SubCaseTwoB
