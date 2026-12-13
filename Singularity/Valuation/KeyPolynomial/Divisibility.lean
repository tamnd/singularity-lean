/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.KeyPolynomial.MacLaneUnique
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Degree divisibility of key polynomials of an augmentation

Item LC-ex-2 of the proof of Statement C. Let `φ` be a key polynomial for `μ`, let `γ < μ φ`, and let `μ' = [μ; φ, γ]`. Then the degree of every key polynomial `ψ` of `μ'` with `μ' ψ ≠ 0` is a multiple of the degree of `φ` (MacLane). The condition `μ' ψ ≠ 0` is needed: a monic polynomial in the support of `μ'` `μ'`-divides no polynomial, so it is a key polynomial in the sense of `KeyPolynomial`.

The proof. Write `n` for the degree of `φ` and `m` for the quotient of the degree of `ψ` by `n`, and let `aⱼ` be the coefficients of the `φ`-expansion of `ψ`. The polynomial `ψ` is `μ'`-equivalent to the sum `g` of the terms `aⱼ φ ^ j` of the largest value `μ' ψ`, and these have `j ≤ m`. The key polynomial `φ` is irreducible, so `aₘ` has an inverse `s` modulo `φ` of degree less than `n`. Each product `s aⱼ` is `μ'`-equivalent to its remainder `rⱼ` modulo `φ`, and `rₘ = 1`. So `s ψ` is `μ'`-equivalent to `h = ∑ rⱼ φ ^ j`, which has degree at most `m n`. Thus `ψ` `μ'`-divides `h`, and the `μ'`-minimality of `ψ` gives `deg ψ ≤ m n`.

## Main results

* `Singularity.KeyPolynomial.irreducible`: a key polynomial `φ` with `μ φ ≠ 0` is irreducible.
* `Singularity.KeyPolynomial.natDegree_dvd_of_augmented`: the degree of `φ` divides the degree of each key polynomial `ψ` of `[μ; φ, γ]` with a nonzero value.
-/

open Polynomial

namespace Singularity

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

section Expansion

variable {φ : K[X]}

/-- If `φ` is monic, then `j` divisions of `f` by `φ` give `0` when `deg f < j deg φ`. -/
theorem iterate_divByMonic_eq_zero_of_lt_mul (hφ : φ.Monic) {f : K[X]} {j : ℕ}
    (hj : f.natDegree < j * φ.natDegree) : (fun g => g /ₘ φ)^[j] f = 0 := by
  induction j generalizing f with
  | zero => simp at hj
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : f /ₘ φ = 0
    · rw [h0, iterate_divByMonic_zero]
    · apply ih
      have hle : φ.degree ≤ f.degree := not_lt.1 (mt (divByMonic_eq_zero_iff hφ).2 h0)
      have := natDegree_le_natDegree hle
      rw [natDegree_divByMonic f hφ]
      rw [add_mul, one_mul] at hj
      omega

/-- If `φ` is monic, then the coefficient `aⱼ` of the `φ`-expansion of `f` is `0` when `deg f < j deg φ`. -/
theorem expansionCoeff_eq_zero_of_lt_mul (hφ : φ.Monic) {f : K[X]} {j : ℕ}
    (hj : f.natDegree < j * φ.natDegree) : expansionCoeff φ f j = 0 := by
  rw [expansionCoeff, iterate_divByMonic_eq_zero_of_lt_mul hφ hj, zero_modByMonic]

/-- A polynomial of degree less than the degree of `φ` has smaller `natDegree`, if `φ` has positive degree. -/
theorem natDegree_lt_of_degree_lt_of_pos {c : K[X]} (hd : 0 < φ.natDegree)
    (hc : c.degree < φ.degree) : c.natDegree < φ.natDegree := by
  by_cases h0 : c = 0
  · rw [h0, natDegree_zero]
    exact hd
  · exact natDegree_lt_natDegree h0 hc

end Expansion

namespace KeyPolynomial

variable {μ : Valuation K[X] Γ₀} {φ : K[X]}

/-- A key polynomial `φ` with `μ φ ≠ 0` is irreducible: a factorisation `φ = f g` into factors of positive degree makes `φ` `μ`-divide `f g`, hence `f` or `g`, against the `μ`-minimality. -/
theorem irreducible (hφ : KeyPolynomial μ φ) (h0 : μ φ ≠ 0) : Irreducible φ := by
  refine (hφ.monic.irreducible_iff_natDegree).2 ⟨hφ.ne_one, fun f g hf hg hfg => ?_⟩
  by_contra hne
  push_neg at hne
  obtain ⟨hf0, hg0⟩ := hne
  have hdeg : φ.natDegree = f.natDegree + g.natDegree := by
    rw [← hfg, hf.natDegree_mul hg]
  have hdvd : MuDvd μ φ (f * g) := ⟨1, by
    unfold MuEquiv
    rw [mul_one, hfg, sub_self, Valuation.map_zero]
    exact zero_lt_iff.2 h0⟩
  rcases hφ.isMuIrreducible.2 f g hdvd with h | h
  · have := hφ.isMuMinimal f hf.ne_zero h
    omega
  · have := hφ.isMuMinimal g hg.ne_zero h
    omega

/-- A nonzero polynomial `a` of degree less than the degree of a key polynomial `φ` with `μ φ ≠ 0` has an inverse modulo `φ` of degree less than the degree of `φ`. -/
theorem exists_mul_modByMonic_eq_one (hφ : KeyPolynomial μ φ) (h0 : μ φ ≠ 0) {a : K[X]}
    (ha0 : a ≠ 0) (ha : a.degree < φ.degree) :
    ∃ s : K[X], s.degree < φ.degree ∧ s * a %ₘ φ = 1 := by
  have hm := hφ.monic
  obtain ⟨u, v, huv⟩ :=
    ((hφ.irreducible h0).coprime_iff_not_dvd.2 (not_dvd_of_degree_lt ha0 ha)).symm
  refine ⟨u %ₘ φ, degree_modByMonic_lt u hm, ?_⟩
  have h1 : (1 : K[X]) %ₘ φ = 1 := (modByMonic_eq_self_iff hm).2 (by
    rw [degree_one]
    exact natDegree_pos_iff_degree_pos.1 hφ.natDegree_pos)
  have hdvd : φ ∣ u %ₘ φ * a - 1 := ⟨-(u /ₘ φ * a + v), by
    rw [modByMonic_eq_sub_mul_div u hm]
    linear_combination huv⟩
  rw [modByMonic_eq_of_dvd_sub hm hdvd, h1]

/-- MacLane's divisibility: let `φ` be a key polynomial for `μ`, let `γ < μ φ`, and let `μ' = [μ; φ, γ]`. Then the degree of `φ` divides the degree of each key polynomial `ψ` of `μ'` with `μ' ψ ≠ 0`. -/
theorem natDegree_dvd_of_augmented {μ' : Valuation K[X] Γ₀} {ψ : K[X]} {γ : Γ₀}
    (hφ : KeyPolynomial μ φ) (h : ∀ f, μ' f = augmentedValuationFun μ φ γ f) (hγ : γ < μ φ)
    (hψ : KeyPolynomial μ' ψ) (hψ0 : μ' ψ ≠ 0) : φ.natDegree ∣ ψ.natDegree := by
  have hμ' : μ' = augmentedValuation μ φ γ hφ hγ.le :=
    Valuation.ext fun f => by rw [h, augmentedValuation_apply]
  subst hμ'
  set w := augmentedValuation μ φ γ hφ hγ.le with hwdef
  have hm := hφ.monic
  have hd := hφ.natDegree_pos
  have h0 : μ φ ≠ 0 := (lt_of_le_of_lt zero_le hγ).ne'
  have hwφ : w φ = γ := augmentedValuation_self hφ hγ.le
  have hwlow : ∀ c : K[X], c.degree < φ.degree → w c = μ c :=
    fun c hc => augmentedValuation_of_degree_lt hφ hγ.le hc
  obtain ⟨m, hmdef⟩ : ∃ m, ψ.natDegree / φ.natDegree = m := ⟨_, rfl⟩
  have hmn : m * φ.natDegree ≤ ψ.natDegree := hmdef ▸ Nat.div_mul_le_self _ _
  have hlt : ψ.natDegree < m * φ.natDegree + φ.natDegree := hmdef ▸ Nat.lt_div_mul_add hd
  set J := (Finset.range (ψ.natDegree + 1)).filter
    (fun j => μ (expansionCoeff φ ψ j) * γ ^ j = w ψ) with hJ
  set g := ∑ j ∈ J, expansionCoeff φ ψ j * φ ^ j with hg
  have hψg : MuEquiv w ψ g := hφ.muEquiv_augmentedValuation_sum_filter hγ.le hψ0
  -- the terms of the largest value have nonzero coefficients and indices at most `m`
  have hJne : ∀ j ∈ J, μ (expansionCoeff φ ψ j) ≠ 0 ∧ γ ^ j ≠ 0 := fun j hj => by
    have hv := (Finset.mem_filter.1 hj).2
    rw [← hv] at hψ0
    exact ⟨left_ne_zero_of_mul hψ0, right_ne_zero_of_mul hψ0⟩
  have hJm : ∀ j ∈ J, j ≤ m := fun j hj => by
    by_contra hjm
    have h2 : (m + 1) * φ.natDegree ≤ j * φ.natDegree := Nat.mul_le_mul (by omega) le_rfl
    rw [add_mul, one_mul] at h2
    have hz := expansionCoeff_eq_zero_of_lt_mul hm (f := ψ) (j := j) (by omega)
    exact (hJne j hj).1 (by rw [hz, Valuation.map_zero])
  -- an inverse `s` of `aₘ` modulo `φ`
  obtain ⟨s, hs, hsm, hs1⟩ : ∃ s : K[X], s.degree < φ.degree ∧ μ s ≠ 0 ∧
      (m ∈ J → s * expansionCoeff φ ψ m %ₘ φ = 1) := by
    by_cases ham : expansionCoeff φ ψ m = 0
    · refine ⟨1, ?_, by rw [Valuation.map_one]; exact one_ne_zero, fun hmJ => ?_⟩
      · rw [degree_one]
        exact natDegree_pos_iff_degree_pos.1 hd
      · exact absurd (by rw [ham, Valuation.map_zero]) (hJne m hmJ).1
    · obtain ⟨s, hs, hs1⟩ :=
        hφ.exists_mul_modByMonic_eq_one h0 ham (degree_expansionCoeff_lt hm ψ m)
      refine ⟨s, hs, fun hs0 => ?_, fun _ => hs1⟩
      have hle := hφ.isMuMinimal.map_eq_max hm (s * expansionCoeff φ ψ m)
      rw [hs1, Valuation.map_one, μ.map_mul s, hs0, zero_mul] at hle
      have h10 : (1 : Γ₀) ≤ 0 := by
        rw [hle]
        exact le_max_left _ _
      exact one_ne_zero (le_antisymm h10 zero_le)
  have hws : w s = μ s := hwlow s hs
  -- each `s aⱼ` is `w`-equivalent to its remainder modulo `φ`
  have hterm : ∀ j ∈ J, w ((s * expansionCoeff φ ψ j - s * expansionCoeff φ ψ j %ₘ φ) * φ ^ j) <
      μ s * w ψ := fun j hj => by
    have hcj := degree_expansionCoeff_lt hm ψ j
    have hequiv : MuEquiv w (s * expansionCoeff φ ψ j) (s * expansionCoeff φ ψ j %ₘ φ) :=
      hφ.muEquiv_augmentedValuation_mul_modByMonic hγ hs hcj (by
        rw [μ.map_mul]
        exact mul_ne_zero hsm (hJne j hj).1)
    unfold MuEquiv at hequiv
    rw [w.map_mul s, hws, hwlow _ hcj] at hequiv
    calc w ((s * expansionCoeff φ ψ j - s * expansionCoeff φ ψ j %ₘ φ) * φ ^ j)
        = w (s * expansionCoeff φ ψ j - s * expansionCoeff φ ψ j %ₘ φ) * γ ^ j := by
          rw [Valuation.map_mul, Valuation.map_pow, hwφ]
      _ < μ s * μ (expansionCoeff φ ψ j) * γ ^ j :=
          mul_lt_mul_of_pos_right hequiv (zero_lt_iff.2 (hJne j hj).2)
      _ = μ s * w ψ := by rw [mul_assoc, (Finset.mem_filter.1 hj).2]
  set hp := ∑ j ∈ J, (s * expansionCoeff φ ψ j %ₘ φ) * φ ^ j with hhp
  have hequiv : MuEquiv w (s * ψ) hp := by
    have e : s * ψ - hp = s * (ψ - g) +
        ∑ j ∈ J, (s * expansionCoeff φ ψ j - s * expansionCoeff φ ψ j %ₘ φ) * φ ^ j := by
      simp only [hhp, hg, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_sub, mul_assoc]
      ring
    unfold MuEquiv
    rw [e, w.map_mul s ψ, hws]
    have hpos : μ s * w ψ ≠ 0 := mul_ne_zero hsm hψ0
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ (Valuation.map_sum_lt _ hpos hterm))
    rw [w.map_mul, hws]
    exact mul_lt_mul_of_pos_left hψg (zero_lt_iff.2 hsm)
  have hdvd : MuDvd w ψ hp := ⟨s, by rw [mul_comm]; exact hequiv.symm⟩
  have hne : hp ≠ 0 := fun h0' => hequiv.symm.ne_zero (by rw [h0', Valuation.map_zero])
  -- the degree of `hp` is at most `m deg φ`
  have hdegh : hp.natDegree ≤ m * φ.natDegree := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine natDegree_mul_le.trans ?_
    rw [hm.natDegree_pow]
    by_cases hjm : j = m
    · rw [hjm] at hj ⊢
      rw [hs1 hj, natDegree_one, zero_add]
    · have h1 := natDegree_lt_of_degree_lt_of_pos hd (degree_modByMonic_lt
        (s * expansionCoeff φ ψ j) hm)
      have h2 : (j + 1) * φ.natDegree ≤ m * φ.natDegree :=
        Nat.mul_le_mul (by have := hJm j hj; omega) le_rfl
      rw [add_mul, one_mul] at h2
      omega
  have hle := hψ.isMuMinimal hp hne hdvd
  exact ⟨m, by rw [mul_comm]; omega⟩

end KeyPolynomial

end Singularity
