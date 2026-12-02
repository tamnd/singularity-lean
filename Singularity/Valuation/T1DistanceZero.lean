/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DistanceNegative
import Singularity.Valuation.GradedPBasis
import Singularity.Valuation.ArtinSchreierPeeling

/-!
# The zero distance case

This file is part of the Lean proof of Target T1 (milestone S10). It proves the zero distance case of the dominant index theorem (DI), kernel 12 of the Lean plan. The language of endpoint weights is in `Singularity.Valuation.T1DistanceFrobenius`.

## The setting

Let `μ'` be the distance of the Frobenius reduced representative, as in `Singularity.Valuation.T1DistanceNegative`. In the case `μ' = 0` the strict separation of that file fails. The proof of DI then takes a representative `f` with distance `0`, that is with all weights at most `1` in multiplicative notation, and with the smallest possible top index `J = max M(f)`. If `J > 1`, then `J = p ^ (b + 1)` and there are two sub-cases.

* Sub-case 2a: the value `β_J` of `f^[J](t)` is in `pΓ`. Then the peeling step `f - ℘(δ X ^ (p ^ b))` with a suitable `δ ∈ K` gives a representative with a smaller top index.
* Sub-case 2b: `β_J ∉ pΓ`. The downward normal form (handbook Lemma 4.4.3) and the finite truncation obstruction of the Hahn representative give a contradiction.

## Main results

* `Singularity.GradedPBasis.exists_valuation_sub_pow_lt`: let `L` be immediate over `K` and let `x` be a graded `p`-basis of `K`. If the value of `u ∈ L` is the `p`-th power of a value of `K`, then there is `δ ∈ K` with `w (u - δ ^ p) < w u`. This is the choice of `δ` in sub-case 2a.
* `Singularity.endpointWeight_artinSchreierPeel`: sub-case 2a. The peeling step keeps the weights at most `1`, and it makes the weight of the index `J` smaller than `1`.
* `Singularity.GradedPBasis.exists_pow_add_odd`: each `c ∈ K` is `φ ^ p + c'` with `c'` odd, that is with no component along the element `1` of the graded `p`-basis.
* `Singularity.GradedPBasis.exists_normalForm`: the downward normal form, Lemma 4.4.3 of the handbook. This is the algebraic part of sub-case 2b.
* `Singularity.exists_isLinearlyDominant_of_zeroDistance`: the zero distance case (kernel 12). The analytic inputs are the fields of the structure `Singularity.ZeroDistanceData`.

## Hypotheses that the file does not prove

The structure `Singularity.ZeroDistanceData` collects them.

* `not_forall_lt_one`: no representative has all its weights smaller than `1`. In additive notation, a representative of a defect step does not have a positive distance. This needs the distance formula (Level 1) and Hensel's lemma in `N` (Level 3).
* `peel_mem`: the peeling step of a representative is a representative. In Target T1, `℘(δ t ^ (p ^ b))` is in `℘(N)` for `δ ∈ K`, so this is true by the definition of a representative.
* `exists_pow_of_top`: the top dominant index `J ≥ 2` is a power of `p` (handbook Lemma 4.2.27). This is a consequence of the distance formula and Lucas's theorem for Hasse derivatives, Level 1.
* `exists_valuation_eq_pow_of_top`: the value of `f^[J](t)` at the top dominant index `J ≥ 2` is a `p`-th power of a value of `K`. This is the exclusion of sub-case 2b. Its proof needs the Hahn representative of `t` (A9.5) with local finiteness (A9.7) and the finite truncation obstruction (A9.9, handbook Lemma 4.2.31), on top of the normal form `Singularity.GradedPBasis.exists_normalForm` that this file proves. The Hahn embedding is Level 3 of the Lean plan.

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4, Lemma 4.4.3 and Theorem 4.4.4, Case 2.
-/

open Finset Polynomial

namespace Singularity

section Residue

variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
  {p : ℕ} {x : ι → K} [Fact p.Prime]

/-- **A residue `p`-th root.** Let `x` be a graded `p`-basis of `K` and let `L` be an immediate extension of `K`. Let `u ∈ L` be nonzero with `w u = v y ^ p` for some `y ∈ K`. Then there is `δ ∈ K` with `w (u - δ ^ p) < w u`. So `δ ^ p` has the value and the leading residue of `u`. -/
theorem GradedPBasis.exists_valuation_sub_pow_lt (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) {u : L} (hu : u ≠ 0) {y : K} (hy : w u = v y ^ p) :
    ∃ δ : K, w (u - algebraMap K L δ ^ p) < w u := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hwu : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp] at hy
    exact hwu hy
  set Y := algebraMap K L y with hY
  have hY0 : Y ≠ 0 := (map_ne_zero (algebraMap K L)).2 hy0
  have hwY : w Y ^ p = w u := by rw [hY, hL.valuation_algebraMap, hy]
  have hwY0 : w (Y ^ p) ≠ 0 := by rw [map_pow, hwY]; exact hwu
  -- The quotient `u / Y ^ p` has the value `1`.
  have hq : w (u * (Y ^ p)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_pow, hwY, mul_inv_cancel₀ hwu]
  obtain ⟨c, hc⟩ := hL.exists_valuation_sub_lt_one _ hq
  have hvc : v c = 1 := by
    rw [← hL.valuation_algebraMap, Valuation.map_eq_of_sub_lt w (by
      rw [Valuation.map_sub_swap, hq]; exact hc), hq]
  -- The component of `c` along `1`.
  obtain ⟨i₀, hi₀⟩ := hB.exists_eq_one
  obtain ⟨b, hb⟩ := hB.exists_sum_eq c
  have hsum := hB.valuation_sum_eq_sup' (ImmediateOver.refl v) b
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hb, hvc] at hsum
  have hrest : ∀ i ∈ univ.erase i₀, v (b i ^ p * x i) < 1 := by
    intro i hi
    have hle : v (b i ^ p * x i) ≤ 1 := by
      rw [hsum]
      exact le_sup' (fun i => v (b i ^ p * x i)) (mem_univ i)
    refine lt_of_le_of_ne hle fun h => ?_
    have hbi : b i ≠ 0 := by
      rintro hbi
      rw [hbi, zero_pow hp, zero_mul, map_zero] at h
      exact zero_ne_one h
    refine hB.valuation_mul_pow_ne i i₀ (ne_of_mem_erase hi) (b i) 1 hbi one_ne_zero ?_
    rw [hi₀, map_one, one_pow, mul_one, ← h, map_mul, map_pow, mul_comm]
  have hc' : v (c - b i₀ ^ p) < 1 := by
    rw [← hb, ← add_sum_erase univ _ (mem_univ i₀), hi₀, mul_one, add_sub_cancel_left]
    exact Valuation.map_sum_lt v one_ne_zero hrest
  refine ⟨y * b i₀, ?_⟩
  have hsplit : u - algebraMap K L (y * b i₀) ^ p =
      Y ^ p * ((u * (Y ^ p)⁻¹ - algebraMap K L c) + algebraMap K L (c - b i₀ ^ p)) := by
    have hYY : Y ^ p * (Y ^ p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero p hY0)
    rw [map_mul, map_sub, map_pow, mul_pow, ← hY]
    linear_combination (-u) * hYY
  rw [hsplit, map_mul]
  calc w (Y ^ p) * w ((u * (Y ^ p)⁻¹ - algebraMap K L c) + algebraMap K L (c - b i₀ ^ p))
      < w (Y ^ p) * 1 := by
        refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hwY0)
        refine (Valuation.map_add w _ _).trans_lt (max_lt hc ?_)
        rw [hL.valuation_algebraMap]
        exact hc'
    _ = w u := by rw [mul_one, map_pow, hwY]

end Residue

section Peel

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)
  {p : ℕ} [Fact p.Prime] [CharP L p]

/-- **The peeling step lowers the top index (sub-case 2a).** Let `J = p ^ (b + 1)`, let all weights of `f` be at most `1`, and let the weights of the indices larger than `J` be smaller than `1`. Let `δ` satisfy `w (f^[J](t) - δ ^ p) < w (f^[J](t))`. Then the peeled polynomial `f - δ ^ p X ^ J + δ X ^ (J / p)` has all its weights at most `1`, and the weights of its indices `j ≥ J` are smaller than `1`. -/
theorem endpointWeight_artinSchreierPeel {t : L} {ℓ : Γ₀} (hℓ : ℓ ≠ 0) {f : L[X]} {b : ℕ}
    {δ : L} (hf : ∀ j, 1 ≤ j → endpointWeight w t ℓ f j ≤ 1)
    (htop : ∀ j, p ^ (b + 1) < j → endpointWeight w t ℓ f j < 1)
    (hδ : w ((hasseDeriv (p ^ (b + 1)) f).eval t - δ ^ p) <
      w ((hasseDeriv (p ^ (b + 1)) f).eval t)) :
    (∀ j, 1 ≤ j → endpointWeight w t ℓ (artinSchreierPeel p b δ f) j ≤ 1) ∧
      ∀ j, p ^ (b + 1) ≤ j → endpointWeight w t ℓ (artinSchreierPeel p b δ f) j < 1 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpb : 1 ≤ p ^ b := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp)
  have hlt : p ^ b < p ^ (b + 1) :=
    Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self b)
  set u := (hasseDeriv (p ^ (b + 1)) f).eval t with hu
  have hJ : endpointWeight w t ℓ (artinSchreierPeel p b δ f) (p ^ (b + 1)) < 1 := by
    rw [endpointWeight, hasseDeriv_artinSchreierPeel_pow_succ, eval_sub, eval_C, ← hu]
    exact (mul_lt_mul_of_pos_right hδ (zero_lt_iff.2 (pow_ne_zero _ hℓ))).trans_le
      (hf (p ^ (b + 1)) (by omega))
  have hδu : w (δ ^ p) = w u := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact hδ
  have hδw : w δ * ℓ ^ p ^ b ≤ 1 := by
    refine le_of_pow_le_of_one_le hp le_rfl ?_
    rw [mul_pow, ← map_pow, hδu, ← pow_mul, ← pow_succ]
    exact hf (p ^ (b + 1)) (by omega)
  have hsmall : endpointWeight w t ℓ (artinSchreierPeel p b δ f) (p ^ b) ≤ 1 := by
    rw [endpointWeight, hasseDeriv_artinSchreierPeel_pow, eval_add, eval_C]
    have hadd := Valuation.map_add w ((hasseDeriv (p ^ b) f).eval t) δ
    rcases max_choice (w ((hasseDeriv (p ^ b) f).eval t)) (w δ) with h | h <;> rw [h] at hadd
    · exact (mul_le_mul_left hadd _).trans (hf (p ^ b) hpb)
    · exact (mul_le_mul_left hadd _).trans hδw
  have hother : ∀ j, j ≠ 0 → j ≠ p ^ (b + 1) → j ≠ p ^ b →
      endpointWeight w t ℓ (artinSchreierPeel p b δ f) j = endpointWeight w t ℓ f j := by
    intro j hj0 h1 h2
    rw [endpointWeight, endpointWeight, hasseDeriv_artinSchreierPeel_of_ne f δ b hj0 h1 h2]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases h1 : j = p ^ (b + 1)
    · rw [h1]
      exact hJ.le
    by_cases h2 : j = p ^ b
    · rw [h2]
      exact hsmall
    rw [hother j (by omega) h1 h2]
    exact hf j hj
  · rcases eq_or_lt_of_le hj with h | h
    · rw [← h]
      exact hJ
    rw [hother j (by omega) (by omega) (by omega)]
    exact htop j h

end Peel

section NormalForm

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι]
  {v : Valuation K Γ₀} {p : ℕ} {x : ι → K}

/-- **An odd element.** The element `c` is odd for the family `x` if it is a sum `∑ i, b i ^ p * x i` with `b i = 0` for each `i` with `x i = 1`. For a graded `p`-basis this means that `c` has no component along `1`. In the Hahn field this is the condition that the support of `c` avoids `pΓ`. -/
def IsPBasisOdd (p : ℕ) (x : ι → K) (c : K) : Prop :=
  ∃ b : ι → K, ∑ i, b i ^ p * x i = c ∧ ∀ i, x i = 1 → b i = 0

variable [Fact p.Prime]

/-- **The `p`-th power part and the odd part.** Let `x` be a graded `p`-basis of `K`. Each `c ∈ K` is `φ ^ p + c'` with `c'` odd, `v (φ ^ p) ≤ v c` and `v c' ≤ v c`. If `v c` is not the `p`-th power of a value, then `v c' = v c`. This is Lemma 4.2.18 of the handbook in the language of graded `p`-bases. -/
theorem GradedPBasis.exists_pow_add_odd (hB : GradedPBasis v p x) (c : K) :
    ∃ φ c' : K, c = φ ^ p + c' ∧ IsPBasisOdd p x c' ∧ v (φ ^ p) ≤ v c ∧ v c' ≤ v c ∧
      ((∀ y : K, v c ≠ v y ^ p) → v c' = v c) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨i₀, hi₀⟩ := hB.exists_eq_one
  obtain ⟨b, hb⟩ := hB.exists_sum_eq c
  have hterm : ∀ i, v (b i ^ p * x i) ≤ v c := by
    intro i
    have h := hB.valuation_le_valuation_sum (ImmediateOver.refl v) b i
    simp only [Algebra.algebraMap_self, RingHom.id_apply, hb] at h
    exact h
  set c' := ∑ i ∈ univ.erase i₀, b i ^ p * x i with hc'
  have hc : c = b i₀ ^ p + c' := by
    rw [← hb, ← add_sum_erase univ _ (mem_univ i₀), hi₀, mul_one]
  have hone : ∀ i, x i = 1 → i = i₀ := by
    intro i hi
    by_contra hne
    exact hB.valuation_mul_pow_ne i i₀ hne 1 1 one_ne_zero one_ne_zero (by rw [hi, hi₀])
  refine ⟨b i₀, c', hc, ⟨Function.update b i₀ 0, ?_, fun i hi => ?_⟩, ?_, ?_, fun hnp => ?_⟩
  · rw [← add_sum_erase univ _ (mem_univ i₀), Function.update_self, zero_pow hp, zero_mul,
      zero_add, hc']
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  · rw [hone i hi, Function.update_self]
  · have h := hterm i₀
    rwa [hi₀, mul_one] at h
  · exact Valuation.map_sum_le v fun i _ => hterm i
  · have hlt : v (b i₀ ^ p) < v c := by
      refine lt_of_le_of_ne ?_ fun h => hnp (b i₀) (by rw [← h, map_pow])
      have h := hterm i₀
      rwa [hi₀, mul_one] at h
    have hc'eq : c' = c - b i₀ ^ p := by rw [hc]; ring
    rw [hc'eq, Valuation.map_sub_eq_of_lt_left v hlt]

variable [CharP K p]

/-- **The downward normal form (handbook Lemma 4.4.3).** Let `x` be a graded `p`-basis of `K`, let `C_0, ..., C_n ∈ K`, and let `ℓ` be an element of the value group with zero. Assume that each weight `v (C_i) * ℓ ^ (p ^ i)` is at most `1`. Then there are `φ_1, ..., φ_n` and `C'_0, ..., C'_n` in `K` such that, with `c = ∑_{i = 1}^n φ_i X ^ (p ^ (i - 1))`,
`∑_{i = 0}^n C_i X ^ (p ^ i) - (c ^ p - c) = ∑_{i = 0}^n C'_i X ^ (p ^ i)`,
each `C'_i` with `i ≥ 1` is odd, and each weight `v (C'_i) * ℓ ^ (p ^ i)` is at most `1`. Let `1 ≤ k ≤ n` be such that `v (C_k)` is not a `p`-th power of a value, the weight of `C_k` is `1`, and the weights of `C_i` for `i > k` are smaller than `1`. Then `v (C'_k) = v (C_k)`.

The identity is an identity of polynomials, so it holds at each element `u` of a field that contains `K`. -/
theorem GradedPBasis.exists_normalForm (hB : GradedPBasis v p x) (ℓ : Γ₀) (n : ℕ) (C : ℕ → K)
    (hC : ∀ i ≤ n, v (C i) * ℓ ^ p ^ i ≤ 1) :
    ∃ φ C' : ℕ → K,
      (∑ i ∈ range (n + 1), Polynomial.C (C i) * X ^ p ^ i) -
          ((∑ i ∈ range n, Polynomial.C (φ (i + 1)) * X ^ p ^ i) ^ p -
            ∑ i ∈ range n, Polynomial.C (φ (i + 1)) * X ^ p ^ i) =
        ∑ i ∈ range (n + 1), Polynomial.C (C' i) * X ^ p ^ i ∧
      (∀ i, 1 ≤ i → i ≤ n → IsPBasisOdd p x (C' i)) ∧
      (∀ i ≤ n, v (C' i) * ℓ ^ p ^ i ≤ 1) ∧
      (∀ k, 1 ≤ k → k ≤ n → (∀ y : K, v (C k) ≠ v y ^ p) → v (C k) * ℓ ^ p ^ k = 1 →
        (∀ i, k < i → i ≤ n → v (C i) * ℓ ^ p ^ i < 1) → v (C' k) = v (C k)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction n generalizing C with
  | zero =>
    refine ⟨fun _ => 0, C, ?_, fun i hi hi' => absurd hi' (by omega), hC,
      fun k hk hk' => absurd hk' (by omega)⟩
    simp only [range_zero, sum_empty, zero_pow hp, sub_zero]
  | succ n ih =>
    obtain ⟨φ, c', hdec, hodd, hφ, hc'le, hc'eq⟩ := hB.exists_pow_add_odd (C (n + 1))
    -- The weight of `φ` at the index `n`.
    have hφw : (v φ * ℓ ^ p ^ n) ^ p ≤ v (C (n + 1)) * ℓ ^ p ^ (n + 1) := by
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
      exact mul_le_mul_left hφ _
    set D : ℕ → K := fun i => if i = n then C n + φ else C i with hD
    have hDn : D n = C n + φ := ite_eq_left rfl
    have hDi : ∀ i, i ≠ n → D i = C i := fun i hi => ite_eq_right hi
    have hDw : ∀ i ≤ n, v (D i) * ℓ ^ p ^ i ≤ 1 := by
      intro i hi
      by_cases hin : i = n
      · rw [hin, hDn]
        have hadd := Valuation.map_add v (C n) φ
        rcases max_choice (v (C n)) (v φ) with h | h <;> rw [h] at hadd
        · exact (mul_le_mul_left hadd _).trans (hC n (by omega))
        · exact (mul_le_mul_left hadd _).trans
            (le_of_pow_le_of_one_le hp le_rfl (hφw.trans (hC (n + 1) le_rfl)))
      · rw [hDi i hin]
        exact hC i (by omega)
    obtain ⟨ψ, D', hid, hodd', hD'w, hstrict⟩ := ih D hDw
    refine ⟨fun j => if j = n + 1 then φ else ψ j, fun i => if i = n + 1 then c' else D' i,
      ?_, ?_, ?_, ?_⟩
    · -- The identity.
      beta_reduce
      have hsumψ : ∑ i ∈ range (n + 1),
          Polynomial.C (if i + 1 = n + 1 then φ else ψ (i + 1)) * X ^ p ^ i =
          ∑ i ∈ range n, Polynomial.C (ψ (i + 1)) * X ^ p ^ i +
            Polynomial.C φ * X ^ p ^ n := by
        rw [sum_range_succ, ite_eq_left rfl]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (by have := mem_range.1 hi; omega)]
      have hsumD' : ∑ i ∈ range (n + 1 + 1),
          Polynomial.C (if i = n + 1 then c' else D' i) * X ^ p ^ i =
          ∑ i ∈ range (n + 1), Polynomial.C (D' i) * X ^ p ^ i +
            Polynomial.C c' * X ^ p ^ (n + 1) := by
        rw [sum_range_succ, ite_eq_left rfl]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (by have := mem_range.1 hi; omega)]
      have hsumD : ∑ i ∈ range (n + 1), Polynomial.C (D i) * X ^ p ^ i =
          ∑ i ∈ range (n + 1), Polynomial.C (C i) * X ^ p ^ i + Polynomial.C φ * X ^ p ^ n := by
        have hlow : ∑ i ∈ range n, Polynomial.C (D i) * X ^ p ^ i =
            ∑ i ∈ range n, Polynomial.C (C i) * X ^ p ^ i :=
          sum_congr rfl fun i hi => by rw [hDi i (by have := mem_range.1 hi; omega)]
        rw [sum_range_succ, sum_range_succ, hDn, map_add, add_mul, hlow]
        ring
      have hpow : (Polynomial.C φ * X ^ p ^ n) ^ p = Polynomial.C (φ ^ p) * X ^ p ^ (n + 1) := by
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
      rw [hsumψ, hsumD', ← hid, add_pow_char, hpow, sum_range_succ _ (n + 1), hdec, map_add,
        hsumD]
      ring
    · intro i hi1 hi
      beta_reduce
      by_cases h : i = n + 1
      · rw [ite_eq_left h]
        exact hodd
      · rw [ite_eq_right h]
        exact hodd' i hi1 (by omega)
    · intro i hi
      beta_reduce
      by_cases h : i = n + 1
      · subst h
        rw [ite_eq_left rfl]
        exact (mul_le_mul_left hc'le _).trans (hC (n + 1) le_rfl)
      · rw [ite_eq_right h]
        exact hD'w i (by omega)
    · intro k hk1 hk hnp hk1w hgt
      beta_reduce
      by_cases h : k = n + 1
      · subst h
        rw [ite_eq_left rfl]
        exact hc'eq hnp
      rw [ite_eq_right h]
      -- The weight of `φ` at the index `n` is smaller than `1`.
      have hφlt : v φ * ℓ ^ p ^ n < 1 := by
        by_contra hge
        push Not at hge
        have h1 : 1 ≤ (v φ * ℓ ^ p ^ n) ^ p := one_le_pow₀ hge
        exact absurd (h1.trans hφw) (not_le.2 (hgt (n + 1) (by omega) le_rfl))
      have hDk : v (D k) = v (C k) := by
        by_cases hkn : k = n
        · rw [hkn] at hk1w ⊢
          rw [hDn, add_comm, Valuation.map_add_eq_of_lt_right v]
          exact lt_of_mul_lt_mul_right' (hφlt.trans_le hk1w.ge)
        · rw [hDi k hkn]
      rw [← hDk]
      refine hstrict k hk1 (by omega) (by rw [hDk]; exact hnp) (by rw [hDk]; exact hk1w)
        fun i hki hi => ?_
      by_cases hin : i = n
      · rw [hin, hDn]
        have hadd := Valuation.map_add v (C n) φ
        rcases max_choice (v (C n)) (v φ) with h' | h' <;> rw [h'] at hadd
        · exact (mul_le_mul_left hadd _).trans_lt (hgt n (by omega) (by omega))
        · exact (mul_le_mul_left hadd _).trans_lt hφlt
      · rw [hDi i hin]
        exact hgt i hki (by omega)

end NormalForm

section ZeroCase

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) (w : Valuation L Γ₀) (p : ℕ)

/-- **The hypotheses of the zero distance case.** The set `Rep` is the set of the polynomial representatives of one Artin-Schreier defect step `℘(θ) = f(t)`, with the endpoint `ℓ` of `t`. The fields are the analytic facts that the proof of the zero distance case uses and that are not proved in this file.

* `not_forall_lt_one`: no representative has a positive distance. Level 1 (the distance formula) and Level 3 (Hensel's lemma in `N`).
* `peel_mem`: the peeling step with `δ ∈ K` keeps a representative. This holds by the definition of a representative.
* `exists_pow_of_top`: a top dominant index `J ≥ 2` is a power of `p` (handbook Lemma 4.2.27). Level 1.
* `exists_valuation_eq_pow_of_top`: at a top dominant index `J ≥ 2`, the value of `f^[J](t)` is a `p`-th power of a value of `K`. This excludes sub-case 2b. Its proof uses `Singularity.GradedPBasis.exists_normalForm` and the finite truncation obstruction of the Hahn representative (A9.5, A9.7, A9.9). Level 3. -/
structure ZeroDistanceData (t : L) (ℓ : Γ₀) (Rep : Set L[X]) : Prop where
  /-- No representative has all its weights smaller than `1`. -/
  not_forall_lt_one : ∀ f ∈ Rep, ¬ ∀ j, 1 ≤ j → endpointWeight w t ℓ f j < 1
  /-- The peeling step with a coefficient in `K` keeps a representative. -/
  peel_mem : ∀ f ∈ Rep, ∀ (b : ℕ) (δ : K), artinSchreierPeel p b (algebraMap K L δ) f ∈ Rep
  /-- A top dominant index `J ≥ 2` of a representative with distance `0` is a power of `p`. -/
  exists_pow_of_top : ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight w t ℓ f j ≤ 1) →
    endpointWeight w t ℓ f J = 1 → (∀ j, J < j → endpointWeight w t ℓ f j < 1) →
    ∃ b, J = p ^ (b + 1)
  /-- At a top dominant index `J ≥ 2`, the value of `f^[J](t)` is a `p`-th power of a value of `K`. -/
  exists_valuation_eq_pow_of_top : ∀ f ∈ Rep, ∀ J, 2 ≤ J →
    (∀ j, 1 ≤ j → endpointWeight w t ℓ f j ≤ 1) → endpointWeight w t ℓ f J = 1 →
    (∀ j, J < j → endpointWeight w t ℓ f j < 1) →
    ∃ y : K, w ((hasseDeriv J f).eval t) = v y ^ p

variable {v w p} {ι : Type*} [Fintype ι] {x : ι → K} [Fact p.Prime] [CharP L p]

/-- **The zero distance case (kernel 12).** Let `x` be a graded `p`-basis of `K`, let `L` be immediate over `K`, and let `Rep` satisfy the hypotheses `Singularity.ZeroDistanceData`. If some representative `f` has all its weights at most `1` (in additive notation, distance `0`), then some representative `g` has `M(g) = {1}`, and the weight of the index `1` of `g` is `1`.

The proof takes a representative with all weights at most `1` and with the smallest top index `J`. If `J ≥ 2`, then `J = p ^ (b + 1)`, the value of `g^[J](t)` is a `p`-th power of a value of `K`, and the peeling step with the residue root `δ` of `Singularity.GradedPBasis.exists_valuation_sub_pow_lt` gives a representative with a smaller top index. -/
theorem exists_isLinearlyDominant_of_zeroDistance (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) {t : L} {ℓ : Γ₀} (hℓ : ℓ ≠ 0) {Rep : Set L[X]}
    (hZ : ZeroDistanceData v w p t ℓ Rep) {f : L[X]} (hf : f ∈ Rep)
    (hf1 : ∀ j, 1 ≤ j → endpointWeight w t ℓ f j ≤ 1) :
    ∃ g ∈ Rep, IsLinearlyDominant w t ℓ g ∧ endpointWeight w t ℓ g 1 = 1 := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  -- `P K` says that some representative has all weights at most `1` and weights smaller than
  -- `1` after the index `K`.
  let P : ℕ → Prop := fun K => ∃ g ∈ Rep, (∀ j, 1 ≤ j → endpointWeight w t ℓ g j ≤ 1) ∧
    ∀ j, K < j → endpointWeight w t ℓ g j < 1
  have hP : ∃ K, P K := by
    refine ⟨f.natDegree, f, hf, hf1, fun j hj => ?_⟩
    rw [endpointWeight, hasseDeriv_eq_zero_of_lt_natDegree f j hj, eval_zero, map_zero, zero_mul]
    exact zero_lt_one
  obtain ⟨g, hg, hg1, hgtop⟩ := Nat.find_spec hP
  set J := Nat.find hP with hJdef
  have hmin : ∀ K < J, ¬ P K := fun K hK => Nat.find_min hP hK
  rcases Nat.lt_or_ge J 2 with hJ | hJ
  · -- The top index is at most `1`.
    have hlt : ∀ j, 2 ≤ j → endpointWeight w t ℓ g j < 1 := fun j hj => hgtop j (by omega)
    have h1 : endpointWeight w t ℓ g 1 = 1 := by
      refine le_antisymm (hg1 1 le_rfl) (not_lt.1 fun h => hZ.not_forall_lt_one g hg ?_)
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact h
      · exact hlt j hj'
    refine ⟨g, hg, fun j hj => ?_, h1⟩
    rw [h1]
    exact hlt j hj
  · -- The top index `J ≥ 2` is dominant, by the choice of `J`.
    have hJ1 : endpointWeight w t ℓ g J = 1 := by
      refine le_antisymm (hg1 J (by omega)) (not_lt.1 fun h => hmin (J - 1) (by omega) ?_)
      refine ⟨g, hg, hg1, fun j hj => ?_⟩
      rcases eq_or_lt_of_le (show J ≤ j by omega) with rfl | hj'
      · exact h
      · exact hgtop j hj'
    obtain ⟨b, hb⟩ := hZ.exists_pow_of_top g hg J hJ hg1 hJ1 hgtop
    obtain ⟨y, hy⟩ := hZ.exists_valuation_eq_pow_of_top g hg J hJ hg1 hJ1 hgtop
    have hu0 : (hasseDeriv J g).eval t ≠ 0 := by
      intro h
      rw [endpointWeight, h, map_zero, zero_mul] at hJ1
      exact zero_ne_one hJ1
    obtain ⟨δ, hδ⟩ := hB.exists_valuation_sub_pow_lt hL hu0 hy
    rw [hb] at hgtop hδ
    obtain ⟨h1, h2⟩ := endpointWeight_artinSchreierPeel w hℓ hg1 hgtop hδ
    exact (hmin (J - 1) (by omega)
      ⟨_, hZ.peel_mem g hg b δ, h1, fun j hj => h2 j (by omega)⟩).elim

end ZeroCase

end Singularity
