/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.KaplanskyStep

/-!
# Kaplansky's uniqueness theorem: the step towards a root

Lemma 4(iv) of the proof of A.4.15 of Volume 10 of the handbook, Kaplansky's uniqueness theorem for maximal immediate extensions under hypothesis A. The setting is that of `Singularity/Monomialization/Valuation/KaplanskyStep.lean`: `(a_ρ)` is a pseudo-Cauchy sequence of algebraic type in `(K, v)` of characteristic `p` with minimal polynomial `q`, `(L, w)` extends `(K, v)` with the same value group and satisfies hypothesis A, `x ∈ L` is a limit of `(a_ρ)` with `q(x) ≠ 0`, and `ε` is the radius of `δ = w(q(x))` (`Singularity.Monomialization.IsRadius`). Valuations are multiplicative.

## Main results

* `Singularity.Monomialization.IsRadius.exists_step`: Lemma 4(iv). There is `y` with `w(y) = ε` and `w(q(x + y)) < δ`. By Lemma 4(iii) (`Singularity.Monomialization.IsRadius.valuation_aeval_add_sub_le`), `x + y` is again a limit.

## The proof

The indices `i` with `β_i ε^i = δ` are powers `p^k` by Lemma 4(ii) (`Singularity.Monomialization.IsRadius.exists_eq_pow`). Take `c` of value `ε` and let `p^n` be the largest such index. Divide the Taylor expansion of `q(x + cT)` by its term `Λ = q_[p^n](x) c^{p^n}`, of value `δ`. The coefficients are in `W`, those of index `i ≥ 1` not of the form `p^k`, `k ≤ n`, have residue `0`, and the residue polynomial is `r_0 + ∑_{k ≤ n} r_{p^k} T^{p^k}` with `r_{p^n} = 1` and `r_0 ≠ 0`. Hypothesis A gives a root for `n ≥ 1`, and `-r_0` is the root for `n = 0`. The root is nonzero because `r_0 ≠ 0`, so a lift `t` of it has value `1`, and `y = ct`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Lemma 12 and Theorem 5.
-/

open Polynomial

open Singularity.Kaplansky (evalVal IsMinimalPoly Extends mul_lt_mul_of_ne_zero_left)

namespace Singularity.Monomialization

variable {ι K L : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [Field L] [Algebra K L] {W : ValuationSubring L} {v : Valuation K W.ValueGroup} {a : ι → K}
  {q : K[X]} {p : ℕ} [hp : Fact p.Prime] [CharP K p] {x : L} {ε : W.ValueGroup}

/-- **Lemma 4(iv) of the proof of A.4.15, the step.** Under hypothesis A, if `q(x) ≠ 0`, there is `y` of value `ε` with `w(q(x + y)) < w(q(x))`. By Lemma 4(iii), `x + y` is again a limit of `(a_ρ)`. -/
theorem IsRadius.exists_step (hA : SatisfiesHypothesisA W p) (hu : Extends v W.valuation)
    (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x)
    (hr : IsRadius v a q p (W.valuation (aeval x q)) ε) (hx0 : aeval x q ≠ 0) :
    ∃ y, W.valuation y = ε ∧ W.valuation (aeval (x + y) q) < W.valuation (aeval x q) := by
  classical
  have hinf := infinite_residueField hA
  have hδ : W.valuation (aeval x q) ≠ 0 := by rwa [Ne, map_eq_zero]
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = (Finset.Icc 1 q.natDegree).filter
      fun i => evalVal v a (hasseDeriv i q) * ε ^ i = W.valuation (aeval x q) := ⟨_, rfl⟩
  have hmemI : ∀ i, i ∈ I ↔ i ∈ Finset.Icc 1 q.natDegree ∧
      evalVal v a (hasseDeriv i q) * ε ^ i = W.valuation (aeval x q) := fun i => by
    rw [hI, Finset.mem_filter]
  have hIne : I.Nonempty := by
    obtain ⟨k, hkd, -, hk⟩ := hr.2.2
    exact ⟨_, (hmemI _).2 ⟨hkd, hk⟩⟩
  have hIpow : ∀ i ∈ I, ∃ k, i = p ^ k := fun i hi =>
    hr.exists_eq_pow hinf hu ha hq hx hδ ((hmemI i).1 hi).1 ((hmemI i).1 hi).2
  obtain ⟨N, hN⟩ := hIpow _ (I.max'_mem hIne)
  have hNI : p ^ N ∈ I := hN ▸ I.max'_mem hIne
  have hNmax : ∀ i ∈ I, i ≤ p ^ N := fun i hi => hN ▸ I.le_max' i hi
  have hNd := ((hmemI _).1 hNI).1
  obtain ⟨c, hc⟩ := W.valuation_surjective ε
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L, Λ = aeval x (hasseDeriv (p ^ N) q) * c ^ p ^ N := ⟨_, rfl⟩
  have hvΛ : W.valuation Λ = W.valuation (aeval x q) := by
    rw [hΛ, map_mul, map_pow, hc, valuation_aeval_hasseDeriv hu ha hq hx (Finset.mem_Icc.1 hNd).1]
    exact ((hmemI _).1 hNI).2
  have hΛ0 : Λ ≠ 0 := by
    intro h
    rw [h, map_zero] at hvΛ
    exact hδ hvΛ.symm
  have hterm : ∀ i, 1 ≤ i →
      W.valuation (aeval x (hasseDeriv i q) * c ^ i) ≤ W.valuation (aeval x q) := by
    intro i hi1
    by_cases hid : i ≤ q.natDegree
    · rw [map_mul, map_pow, hc, valuation_aeval_hasseDeriv hu ha hq hx hi1]
      exact hr.mul_pow_le hinf hu ha hq hx (Finset.mem_Icc.2 ⟨hi1, hid⟩)
    · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega), map_zero, zero_mul, map_zero]
      exact zero_le
  have htermlt : ∀ i, 1 ≤ i → i ∉ I →
      W.valuation (aeval x (hasseDeriv i q) * c ^ i) < W.valuation (aeval x q) := by
    intro i hi1 hiI
    refine lt_of_le_of_ne (hterm i hi1) fun h => ?_
    by_cases hid : i ≤ q.natDegree
    · refine hiI ((hmemI i).2 ⟨Finset.mem_Icc.2 ⟨hi1, hid⟩, ?_⟩)
      rwa [map_mul, map_pow, hc, valuation_aeval_hasseDeriv hu ha hq hx hi1] at h
    · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega), map_zero, zero_mul, map_zero] at h
      exact hδ h.symm
  -- The coefficients of the Taylor expansion, divided by the term of index `p^N`.
  obtain ⟨B, hBi⟩ : ∃ B : ℕ → L, ∀ i, B i = aeval x (hasseDeriv i q) * c ^ i / Λ :=
    ⟨_, fun _ => rfl⟩
  have hvB0 : W.valuation (B 0) = 1 := by
    rw [hBi, hasseDeriv_zero', pow_zero, mul_one, map_div₀, hvΛ, div_self hδ]
  have hBmem : ∀ i, B i ∈ W := by
    intro i
    rw [← W.valuation_le_one_iff]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hvB0.le
    · rw [hBi, map_div₀, hvΛ]
      exact (div_le_one₀ (zero_lt_iff.2 hδ)).2 (hterm i hi)
  obtain ⟨b, hbL⟩ : ∃ b : ℕ → W, ∀ i, (b i : L) = B i := ⟨fun i => ⟨B i, hBmem i⟩, fun _ => rfl⟩
  obtain ⟨r, hri⟩ : ∃ r : ℕ → IsLocalRing.ResidueField W, ∀ i, r i = IsLocalRing.residue W (b i) :=
    ⟨_, fun _ => rfl⟩
  have hr0 : r 0 ≠ 0 := by
    intro h
    rw [hri] at h
    have := valuation_lt_one_of_residue_eq_zero h
    rw [hbL, hvB0] at this
    exact lt_irrefl _ this
  have hrN : r (p ^ N) = 1 := by
    have hb1 : b (p ^ N) = 1 := Subtype.ext
      ((hbL _).trans ((hBi _).trans ((congrArg (· / Λ) hΛ.symm).trans (div_self hΛ0))))
    rw [hri, hb1, map_one]
  have hrz : ∀ i, 1 ≤ i → i ∉ I → r i = 0 := by
    intro i hi hiI
    rw [hri, IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff, hbL, hBi, map_div₀, hvΛ]
    exact (div_lt_one₀ (zero_lt_iff.2 hδ)).2 (htermlt i hi hiI)
  -- The Taylor expansion of `q(x + cT)` and its residue.
  have htaylor : ∀ T : W, aeval (x + c * T) q =
      Λ * ((∑ i ∈ Finset.Icc 0 q.natDegree, b i * T ^ i : W) : L) := by
    intro T
    rw [aeval_add_eq_sum q le_rfl, ← W.algebraMap_apply (∑ i ∈ Finset.Icc 0 q.natDegree, b i * T ^ i),
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, W.algebraMap_apply, W.algebraMap_apply, hbL, hBi]
    field_simp
    ring
  have hres : ∀ T : W, IsLocalRing.residue W (∑ i ∈ Finset.Icc 0 q.natDegree, b i * T ^ i) =
      r 0 + ∑ k ∈ Finset.range (N + 1), r (p ^ k) * IsLocalRing.residue W T ^ p ^ k := by
    intro T
    rw [map_sum]
    simp only [map_mul, map_pow, ← hri]
    have hsub : insert 0 ((Finset.range (N + 1)).image (p ^ ·)) ⊆ Finset.Icc 0 q.natDegree := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_image] at hi
      rcases hi with rfl | ⟨k, hk, rfl⟩
      · exact Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩
      · rw [Finset.mem_range] at hk
        have h1 := Nat.pow_le_pow_right hp.out.pos (Nat.lt_succ_iff.1 hk)
        have h2 := (Finset.mem_Icc.1 hNd).2
        exact Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
    have hzero : ∀ i ∈ Finset.Icc 0 q.natDegree,
        i ∉ insert 0 ((Finset.range (N + 1)).image (p ^ ·)) →
          r i * IsLocalRing.residue W T ^ i = 0 := by
      intro i _ hiJ
      have hi1 : 1 ≤ i := by
        by_contra h0
        apply hiJ
        rw [show i = 0 by omega]
        exact Finset.mem_insert_self _ _
      rw [hrz i hi1 fun hiI => ?_, zero_mul]
      obtain ⟨k, rfl⟩ := hIpow _ hiI
      apply hiJ
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, Finset.mem_range.2 ?_, rfl⟩)
      have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 (hNmax _ hiI)
      omega
    have h0J : 0 ∉ (Finset.range (N + 1)).image (p ^ ·) := by
      rw [Finset.mem_image]
      rintro ⟨k, -, hk⟩
      exact pow_ne_zero k hp.out.ne_zero hk
    have hinj : Set.InjOn (p ^ ·) ↑(Finset.range (N + 1)) :=
      fun k _ l _ h => Nat.pow_right_injective hp.out.two_le h
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert h0J, Finset.sum_image hinj, pow_zero,
      mul_one]
  -- Hypothesis A solves the residue equation.
  obtain ⟨tb, htb⟩ : ∃ tb : IsLocalRing.ResidueField W,
      r 0 + ∑ k ∈ Finset.range (N + 1), r (p ^ k) * tb ^ p ^ k = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · refine ⟨-r 0, ?_⟩
      rw [Finset.sum_range_one, hrN, pow_zero, pow_one]
      ring
    · obtain ⟨z, hz⟩ := hA.2 N hN1 (fun k => r (p ^ (k : ℕ))) (r 0)
      refine ⟨z, ?_⟩
      rw [Finset.sum_range_succ, hrN, one_mul,
        ← Fin.sum_univ_eq_sum_range (fun k => r (p ^ k) * z ^ p ^ k) N]
      linear_combination hz
  obtain ⟨T, rfl⟩ := IsLocalRing.residue_surjective tb
  have hT : IsLocalRing.residue W T ≠ 0 := by
    intro h0
    have hs0 : ∑ k ∈ Finset.range (N + 1), r (p ^ k) * (0 : IsLocalRing.ResidueField W) ^ p ^ k
        = 0 := Finset.sum_eq_zero fun k _ => by
      rw [zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
    rw [h0, hs0, add_zero] at htb
    exact hr0 htb
  have hsum := valuation_lt_one_of_residue_eq_zero
    (t := ∑ i ∈ Finset.Icc 0 q.natDegree, b i * T ^ i) (by rw [hres T]; exact htb)
  refine ⟨c * T, by rw [map_mul, hc, valuation_eq_one_of_residue_ne_zero hT, mul_one], ?_⟩
  rw [htaylor T, map_mul, hvΛ]
  calc W.valuation (aeval x q) * W.valuation _ < W.valuation (aeval x q) * 1 :=
        mul_lt_mul_of_ne_zero_left hδ hsum
    _ = W.valuation (aeval x q) := mul_one _


end Singularity.Monomialization
