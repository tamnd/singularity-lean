/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2TameDescent
import Singularity.Valuation.T1ConjugateSwap

/-!
# The conjugate approximation and the swap over an algebraically maximal base for Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580). The file `Singularity/Valuation/T2TameDescent.lean` reduces the hypothesis B7, `Singularity.T2Assembly.TameDescent` (Volume 9, Proposition 5.4.12 of the handbook, with Lemma 5.4.11), to two named hypotheses for a prime `p`: `Singularity.T2TameDescent.ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11) and `Singularity.T2TameDescent.SwapCoordinate` (Lemma 4.5.10). This file proves the two hypotheses. So B7 holds for each prime `p`.

## The statement

Let `B` be an algebraically maximal intermediate field of `Ω/k` in the setting of Section 5.4, and let `θ` be a coordinate of `L = B(θ)^h` over `B`. We use multiplicative notation and write `γ_c = w(θ - c)` for `c ∈ B`, and `P_i` for the Hasse derivative of index `i` of a polynomial `P`.

* The swap (Lemma 4.5.10, for `β_1 = 0`). Let `P` have coefficients in `B`, `w(P_1(θ)) = 1` and `w(P_i(θ)) γ_b ^ (i - 1) < 1` for each `i ≥ 2` and one `b ∈ B`. Then `P(θ)` is a coordinate of `L` over `B`, and each bound of the distance of `θ` is a bound of the distance of `P(θ)`.
* The approximation of a conjugate (Lemmas 4.5.8 and 4.5.11). Let `θ'` be a second coordinate of `L` over `B` with the same distance. Then there is `P` with coefficients in `B`, `w(θ' - P(θ)) < w(y₀)` for a bound `y₀` of the distance, `w(P_1(θ)) = 1`, and `w(P_i(θ)) γ_b ^ (i - 1) < 1` for each `i ≥ 2` and one `b ∈ B`.

## Main results

* `Singularity.T2ConjugateSwap.conjugateApproximation_holds`: `Singularity.T2TameDescent.ConjugateApproximation p r` holds for each `p` and `r`.
* `Singularity.T2ConjugateSwap.swapCoordinate_holds`: `Singularity.T2TameDescent.SwapCoordinate p r` holds for each `p` and `r`.
* `Singularity.T2ConjugateSwap.tameDescent_holds`: for a prime `p`, the hypothesis B7, `Singularity.T2Assembly.TameDescent p r`, holds.
* `Singularity.T2ConjugateSwap.isCoordinateOver_eval` (Lemma 4.5.10): the swap `θ ↦ P(θ)` over a general algebraically maximal base.
* `Singularity.T2ConjugateSwap.exists_conjugate_approx` (Lemmas 4.5.8 and 4.5.11): the approximation of a conjugate over a general algebraically maximal base, when the value group is archimedean and `B(θ)` is dense in `B(θ)^h`.

## The proof

The proofs are the proofs of `Singularity.T1ConjugateSwap.swapCoordinate_holds` and `Singularity.T1ConjugateSwap.conjugateApproximation_holds`, with a general base `B` in place of the monomial base `k(z)^h`. These proofs use four properties of the base and of the setting:

1. The base `B` is algebraically maximal. This is a hypothesis of `ConjugateApproximation` and `SwapCoordinate`. With the immediacy of `L/B`, it gives the bound of Lemma 4.5.7 (`exists_hasseDeriv_le`) and the transcendence of `P(θ)` (`exists_le_of_mem`).
2. The extension `L/B` is immediate. This is part of `Singularity.T2Assembly.IsCoordinateOver`.
3. The field `B(θ)` is dense in `B(θ)^h` (Lemma 4.5.1). In the setting of Target T2 this is `Singularity.T2Assembly.exists_valuation_sub_lt`.
4. The value group of `w` is archimedean. In the setting of Target T2 this is `Singularity.T2UnionMaximal.mulArchimedean_of_isT2Setting`.

The proofs do not use the monomials `z`. The only place where the T1 proof uses `z` is the transcendence of `P(θ)`: the T1 coordinate asks that `z, P(θ)` are algebraically independent over `k`. The T2 coordinate asks only that `P(θ)` is transcendental over `B`, and this follows from step 1 directly. The proofs do not use that `p` is prime. Only `PowerBaseMaximal` (`Singularity.T2TameDescent.powerBaseMaximal_of_prime`) needs it, so `tameDescent_holds` is stated for a prime `p`.

## What is not proved

* The other hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Section 5.4 (Lemma 5.4.11 and Proposition 5.4.12) and Section 4.5 (Lemmas 4.5.1, 4.5.7, 4.5.8, 4.5.10 and 4.5.11).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T2ConjugateSwap

universe u

open T1Perturbation T2Assembly T2Perturbation
open T1ConjugateSwap (exists_map_eq coeff_map_mem eval_mem coeff_sub_mem coeff_C_mem coeff_X_mem
  coeff_comp_mem exists_le_le exists_continuity exists_mul_pow_lt exists_mul_le_of_lt_one
  eq_one_of_eq_mul_pow exists_dominant_of_finset mem_of_eval_mem)

/-! ### Polynomials near a coordinate over a general base -/

section Coordinate

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {B L : IntermediateField k Ω} {θ : Ω}

/-- **The bound of Lemma 4.5.7 over `B`.** Let `B` be algebraically maximal, and let `R` have coefficients in `B`. Then some `a ∈ B` has `w(R_i(θ)) γ_a ^ i ≤ w(R(θ))` for each `i`. This is `Singularity.T1ConjugateSwap.exists_hasseDeriv_le` over a general base. -/
theorem exists_hasseDeriv_le (hB : IsAlgebraicallyMaximalIn B W.valuation)
    (h : IsCoordinateOver W B L θ) {R : Polynomial Ω} (hR : ∀ n, R.coeff n ∈ B) :
    ∃ a ∈ B, ∀ i, W.valuation ((hasseDeriv i R).eval θ) * W.valuation (θ - a) ^ i ≤
      W.valuation (R.eval θ) := by
  classical
  obtain ⟨RB, rfl⟩ := exists_map_eq hR
  obtain ⟨a, ha, har⟩ := exists_le_of_finset (fun α hα => IsCoordinateOver.exists_le hB h hα)
    (RB.map (algebraMap _ Ω)).roots.toFinset
    (fun α hα => isAlgebraic_of_mem_roots (Multiset.mem_toFinset.1 hα))
  exact ⟨a, ha, fun i => valuation_hasseDeriv_mul_pow_le _ θ
    (fun r hr => har r (Multiset.mem_toFinset.2 hr)) i⟩

/-- **The Taylor tail.** Let `B` be algebraically maximal, let `f` have coefficients in `B` and let `d ∈ B`. Then for `c` near `θ`, `w(f(c) - f(θ)) ≤ w(f(θ) - d)`. -/
theorem exists_eval_sub_le (hB : IsAlgebraicallyMaximalIn B W.valuation)
    (h : IsCoordinateOver W B L θ) {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ B) {d : Ω}
    (hd : d ∈ B) :
    ∃ a ∈ B, ∀ c : Ω, W.valuation (θ - c) ≤ W.valuation (θ - a) →
      W.valuation (f.eval c - f.eval θ) ≤ W.valuation (f.eval θ - d) := by
  obtain ⟨a, ha, hle⟩ := exists_hasseDeriv_le hB h (R := f - C d)
    (coeff_sub_mem hf (coeff_C_mem hd))
  refine ⟨a, ha, fun c hc => ?_⟩
  have e : f.eval c - f.eval θ = (f - C d).eval c - (f - C d).eval θ := by
    simp only [eval_sub, eval_C, sub_sub_sub_cancel_right]
  have e2 : f.eval θ - d = (f - C d).eval θ := by rw [eval_sub, eval_C]
  rw [e, e2]
  refine valuation_eval_sub_eval_le W.valuation (f - C d) θ c fun j _ => ?_
  calc W.valuation ((hasseDeriv j (f - C d)).eval θ) * W.valuation (c - θ) ^ j
      ≤ W.valuation ((hasseDeriv j (f - C d)).eval θ) * W.valuation (θ - a) ^ j := by
        rw [Valuation.map_sub_swap]
        exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hc j)
    _ ≤ _ := hle j

/-- **The roots are far, for an element of `L`.** Let `B` be algebraically maximal, let `t ∈ L` with `t ∉ B`, and let `α` be algebraic over `B`. Then some `a ∈ B` has `w(t - a) ≤ w(t - α)`. -/
theorem exists_le_of_mem (hB : IsAlgebraicallyMaximalIn B W.valuation)
    (h : IsCoordinateOver W B L θ) {t : Ω} (ht : t ∈ L) (ht0 : ∀ a ∈ B, t - a ≠ 0) {α : Ω}
    (hα : IsAlgebraic B α) : ∃ a ∈ B, W.valuation (t - a) ≤ W.valuation (t - α) := by
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hB hα
  refine ⟨b, b.2, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨b', hb', hlt'⟩ := T1Perturbation.exists_sub_lt_of_immediate
    (IsCoordinateOver.base_le h) h.value h.residue
    (L.sub_mem ht (IsCoordinateOver.base_le h b.2)) (ht0 b b.2)
  have hlt'' : W.valuation (t - ((b : Ω) + b')) < W.valuation (t - b) := by
    rw [← sub_sub]
    exact hlt'
  have h1 : W.valuation (α - b) = W.valuation (t - b) := by
    have e : α - b = (t - b) - (t - α) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have h2 : W.valuation (α - ((b : Ω) + b')) < W.valuation (t - b) := by
    have e : α - ((b : Ω) + b') = (t - ((b : Ω) + b')) - (t - α) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt'' hlt)
  have h3 := hb ⟨(b : Ω) + b', add_mem b.2 hb'⟩
  simp only [IntermediateField.algebraMap_apply] at h3
  rw [h1] at h3
  exact absurd (h3.trans_lt h2) (lt_irrefl _)

/-- **The approximation** (Volume 9, Lemma 4.5.8 of the handbook, over a general base). Let `B(θ)` be dense in `L = B(θ)^h`, and let the value group be archimedean. Then for each `t ∈ L` and `y ≠ 0` there is `f` with coefficients in `B` and `w(t - f(θ)) < w(y)`.

The density gives `c = P₀(θ) / R₀(θ)` near `t`, with `P₀, R₀ ∈ B[X]`. Take `b ∈ B` with `w(R₀(θ) - b) < w(R₀(θ))`, and put `e = 1 - R₀(θ) / b`. Then `w(e) < 1`, and `f = P₀ b⁻¹ (1 + e + ... + e ^ (m - 1))`, with `e` read as a polynomial, gives `c - f(θ) = c e ^ m`. -/
theorem exists_approx [MulArchimedean W.ValueGroup]
    (hdense : ∀ t y : Ω, t ∈ henselization W.valuation (B ⊔ adjoin k {θ}) →
      y ≠ 0 → ∃ c ∈ B ⊔ adjoin k {θ}, W.valuation (t - c) < W.valuation y)
    (h : IsCoordinateOver W B L θ) {t : Ω} (ht : t ∈ L) {y : Ω} (hy : y ≠ 0) :
    ∃ f : Polynomial Ω, (∀ n, f.coeff n ∈ B) ∧ W.valuation (t - f.eval θ) < W.valuation y := by
  classical
  have hBL : B ≤ L := IsCoordinateOver.base_le h
  obtain ⟨c, hc, htc⟩ := hdense t y (by rw [h.henselization_eq]; exact ht) hy
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hc
  obtain ⟨P₀, R₀, hPR₀⟩ := (mem_adjoin_simple_iff B c).1 hc
  by_cases hR0 : aeval θ R₀ = 0
  · refine ⟨0, fun n => by rw [coeff_zero]; exact B.zero_mem, ?_⟩
    rw [eval_zero]
    rw [hPR₀, hR0, div_zero] at htc
    exact htc
  set r := aeval θ R₀ with hr
  have hrL : r ∈ L := by
    rw [hr, ← eval_map_algebraMap]
    exact eval_mem (fun n => hBL (coeff_map_mem R₀ n)) h.mem
  obtain ⟨b, hb, hrb⟩ := T1Perturbation.exists_sub_lt_of_immediate hBL h.value h.residue hrL hR0
  have hvb : W.valuation b = W.valuation r := by
    have e : b = r - (r - b) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hrb]
  have hr0 : W.valuation r ≠ 0 := (Valuation.ne_zero_iff _).2 hR0
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvb
    exact hr0 hvb.symm
  set e := 1 - r * b⁻¹ with he
  have hev : W.valuation e < 1 := by
    have h1 : e = (b - r) * b⁻¹ := by
      rw [he]
      field_simp
    rw [h1, map_mul, map_inv₀, Valuation.map_sub_swap, hvb]
    calc W.valuation (r - b) * (W.valuation r)⁻¹ < W.valuation r * (W.valuation r)⁻¹ :=
          mul_lt_mul_of_pos_right hrb (inv_pos.2 (zero_lt_iff.2 hr0))
      _ = 1 := mul_inv_cancel₀ hr0
  obtain ⟨m, hm⟩ := exists_mul_pow_lt (W.valuation c) hev ((Valuation.ne_zero_iff _).2 hy)
  set b' : B := ⟨b, hb⟩ with hb'
  set F : Polynomial Ω := (P₀ * C b'⁻¹ * ∑ j ∈ Finset.range m, (1 - R₀ * C b'⁻¹) ^ j).map
    (algebraMap B Ω) with hF
  refine ⟨F, coeff_map_mem _, ?_⟩
  have hb'inv : ((b'⁻¹ : B) : Ω) = b⁻¹ := by
    rw [IntermediateField.coe_inv]
  have hFθ : F.eval θ = c * (1 - e ^ m) := by
    rw [hF, eval_map_algebraMap]
    simp only [map_mul, map_sum, map_pow, map_sub, map_one, aeval_C,
      IntermediateField.algebraMap_apply]
    rw [hb'inv, ← hr, ← he, hPR₀, ← mul_neg_geom_sum]
    have h1 : 1 - e = r * b⁻¹ := by
      rw [he]
      ring
    rw [h1]
    field_simp
  have e2 : t - F.eval θ = (t - c) + c * e ^ m := by
    rw [hFθ]
    ring
  rw [e2]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt htc ?_)
  rw [map_mul, map_pow]
  exact hm

/-- **The dominant index** (Volume 9, Lemma 4.5.7 of the handbook, over a general base). Let `f(c) ≠ f(θ)` for some `c ∈ B`. Then some index `J ≥ 1` with `f_J(θ) ≠ 0` and some `c₀ ∈ B` have this property: for each `c ∈ B` with `γ_c ≤ γ_{c₀}`, the term of index `J` of the Taylor expansion at `θ` is strictly larger than each other term of index `i ≥ 1`, and `w(f(c) - f(θ)) = w(f_J(θ)) γ_c ^ J`. -/
theorem exists_dominant (h : IsCoordinateOver W B L θ) (f : Polynomial Ω)
    (hf : ∃ c ∈ B, f.eval c ≠ f.eval θ) :
    ∃ J, 1 ≤ J ∧ (hasseDeriv J f).eval θ ≠ 0 ∧ ∃ c₀ ∈ B, ∀ c ∈ B,
      W.valuation (θ - c) ≤ W.valuation (θ - c₀) →
      (∀ i, 1 ≤ i → i ≠ J → W.valuation ((hasseDeriv i f).eval θ) * W.valuation (θ - c) ^ i <
        W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J) ∧
      W.valuation (f.eval c - f.eval θ) =
        W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J := by
  classical
  set Γ : Set W.ValueGroup := {γ | ∃ c ∈ B, γ = W.valuation (θ - c)} with hΓ
  have hne : Γ.Nonempty := ⟨_, 0, B.zero_mem, rfl⟩
  have hmin : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, γ' < γ := by
    rintro γ ⟨c, hc, rfl⟩
    obtain ⟨c', hc', hlt⟩ := IsCoordinateOver.exists_lt h hc
    exact ⟨_, ⟨c', hc', rfl⟩, hlt⟩
  have h0 : ∀ γ ∈ Γ, γ ≠ 0 := by
    rintro γ ⟨c, hc, rfl⟩
    exact (Valuation.ne_zero_iff _).2 (IsCoordinateOver.sub_ne_zero_of_mem h hc)
  let A : ℕ → W.ValueGroup := fun i => W.valuation ((hasseDeriv i f).eval θ)
  let S := (Finset.Icc 1 f.natDegree).filter (fun i => A i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨c, hc, hfc⟩ := hf
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    apply hfc
    rw [← sub_eq_zero, eval_sub_eval_eq_sum_hasseDeriv f le_rfl θ c]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hAi : A i = 0 := by
      by_contra hAi
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨hi, hAi⟩
      rw [hS0] at hiS
      exact Finset.notMem_empty i hiS
    rw [(Valuation.zero_iff _).1 hAi, zero_mul]
  obtain ⟨J, hJS, γ₀, ⟨c₀, hc₀, rfl⟩, hdom⟩ := exists_dominant_of_finset hne hmin h0 A S hSne
    (fun i hi => (Finset.mem_filter.1 hi).2)
  have hJ := Finset.mem_filter.1 hJS
  have hJ1 : 1 ≤ J := (Finset.mem_Icc.1 hJ.1).1
  refine ⟨J, hJ1, fun h0' => hJ.2 (by show W.valuation _ = 0; rw [h0', map_zero]), c₀, hc₀,
    fun c hc hle => ?_⟩
  have hγ : W.valuation (θ - c) ∈ Γ := ⟨c, hc, rfl⟩
  have hpos : 0 < W.valuation (θ - c) := zero_lt_iff.2 (h0 _ hγ)
  have hAJ : 0 < A J * W.valuation (θ - c) ^ J := mul_pos (zero_lt_iff.2 hJ.2) (pow_pos hpos J)
  have hall : ∀ i, 1 ≤ i → i ≠ J →
      A i * W.valuation (θ - c) ^ i < A J * W.valuation (θ - c) ^ J := by
    intro i hi hiJ
    by_cases hiS : i ∈ S
    · exact hdom _ hγ hle i hiS hiJ
    · have hAi : A i = 0 := by
        by_contra hAi
        rcases le_or_gt i f.natDegree with hid | hid
        · exact hiS (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi, hid⟩, hAi⟩)
        · apply hAi
          show W.valuation _ = 0
          rw [hasseDeriv_eq_zero_of_lt_natDegree f i hid, eval_zero, map_zero]
      rw [hAi, zero_mul]
      exact hAJ
  refine ⟨hall, ?_⟩
  have hval := valuation_eval_sub_eval_eq_of_dominant W.valuation f θ c hJ.1 (fun i hi hiJ => by
    rw [Valuation.map_sub_swap]
    exact hall i (Finset.mem_Icc.1 hi).1 hiJ)
  rw [hval, Valuation.map_sub_swap]

/-- **The swap** (Volume 9, Lemma 4.5.10 of the handbook, for `β_1 = 0`, over a general base). Let `B` be algebraically maximal, let `θ` be a coordinate of `L` over `B`, and let `P` have coefficients in `B` with `w(P_1(θ)) = 1` and `w(P_i(θ)) γ_b ^ (i - 1) < 1` for each `i ≥ 2`. Then `P(θ)` is a coordinate of `L` over `B`, and each bound of the distance of `θ` is a bound of the distance of `P(θ)`.

Proof. The bound of Lemma 4.5.7 for `P - b'` gives `a ∈ B` with `γ_a ≤ w(P(θ) - b')`. So each bound of the distance of `θ` is a bound of the distance of `P(θ)`. Since `B` is algebraically maximal and `L/B` is immediate, `P(θ)` is transcendental over `B`. Let `D = B(P(θ))^h`. Then `θ` is a simple root of `P - P(θ)` over the henselian field `D`, and `Singularity.T1ConjugateSwap.mem_of_eval_mem` gives `θ ∈ D`. So `D = L`. -/
theorem isCoordinateOver_eval (hB : IsAlgebraicallyMaximalIn B W.valuation)
    (h : IsCoordinateOver W B L θ) {P : Polynomial Ω} (hP : ∀ n, P.coeff n ∈ B)
    (hP1 : W.valuation ((hasseDeriv 1 P).eval θ) = 1) {b : Ω} (hb : b ∈ B)
    (hPi : ∀ i, 2 ≤ i →
      W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1) :
    IsCoordinateOver W B L (P.eval θ) ∧
      ∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) →
        ∀ b ∈ B, W.valuation c ≤ W.valuation (P.eval θ - b) := by
  classical
  have hBL : B ≤ L := IsCoordinateOver.base_le h
  have huL : P.eval θ ∈ L := eval_mem (fun n => hBL (hP n)) h.mem
  -- Each bound of the distance of `θ` is a bound of the distance of `P(θ)`.
  have hdist : ∀ b' ∈ B, ∃ a ∈ B, W.valuation (θ - a) ≤ W.valuation (P.eval θ - b') := by
    intro b' hb'
    obtain ⟨a, ha, hle⟩ := exists_hasseDeriv_le hB h (R := P - C b')
      (coeff_sub_mem hP (coeff_C_mem hb'))
    refine ⟨a, ha, ?_⟩
    have h1 := hle 1
    rw [map_sub, hasseDeriv_C 1 b' one_pos, sub_zero, hP1, one_mul, pow_one, eval_sub,
      eval_C] at h1
    exact h1
  have hlow : ∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) →
      ∀ b ∈ B, W.valuation c ≤ W.valuation (P.eval θ - b) := by
    intro c hc b' hb'
    obtain ⟨a, ha, hle⟩ := hdist b' hb'
    exact (hc a ha).trans hle
  obtain ⟨y₀, hy₀, hy₀d⟩ := h.distance
  have hu0 : ∀ a ∈ B, P.eval θ - a ≠ 0 := by
    intro a ha h0
    have h1 := hlow y₀ hy₀d a ha
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h1
    exact hy₀ h1
  -- The transcendence of `P(θ)`.
  have htr : Transcendental B (P.eval θ) := by
    intro halg
    obtain ⟨a, ha, hle⟩ := exists_le_of_mem hB h huL hu0 halg
    rw [sub_self, map_zero, le_zero_iff, Valuation.zero_iff] at hle
    exact hu0 a ha hle
  -- The field `B(P(θ))^h` contains `θ`.
  have hH := isHenselizationIn_henselization W.valuation (B ⊔ adjoin k {P.eval θ})
  have hBD : B ≤ henselization W.valuation (B ⊔ adjoin k {P.eval θ}) :=
    le_sup_left.trans hH.le
  have huD : P.eval θ ∈ henselization W.valuation (B ⊔ adjoin k {P.eval θ}) :=
    hH.le ((le_sup_right : adjoin k {P.eval θ} ≤ _) (mem_adjoin_simple_self k _))
  have hθD : θ ∈ henselization W.valuation (B ⊔ adjoin k {P.eval θ}) :=
    mem_of_eval_mem hH.isHenselianIn (fun n => hBD (hP n)) huD hP1 (hBD hb) hPi
  refine ⟨⟨htr, ?_, h.value, h.residue, ⟨y₀, hy₀, hlow y₀ hy₀d⟩⟩, hlow⟩
  have hLh : IsHenselianIn W.valuation L := by
    rw [← h.henselization_eq]
    exact (isHenselizationIn_henselization W.valuation _).isHenselianIn
  refine le_antisymm (hH.le_of_isHenselianIn L hLh (sup_le hBL (adjoin_simple_le_iff.2 huL))) ?_
  rw [← h.henselization_eq]
  exact (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
    hH.isHenselianIn (sup_le hBD (adjoin_simple_le_iff.2 hθD))

/-- **The approximation of a conjugate** (Volume 9, Lemmas 4.5.8 and 4.5.11 of the handbook, over a general base). Let `B` be algebraically maximal, let the value group be archimedean, and let each henselization be dense. Let `θ` and `θ'` be coordinates of `L` over `B` with the same distance. Then there is `P` with coefficients in `B`, `w(θ' - P(θ)) < w(y₀)` for a bound `y₀` of the distance, `w(P_1(θ)) = 1` and `w(P_i(θ)) γ_b ^ (i - 1) < 1` for each `i ≥ 2` and one `b ∈ B`.

Proof. This is the proof of `Singularity.T1ConjugateSwap.exists_conjugate_approx` over `B`. The density gives `f` and `g` with coefficients in `B`, `f(θ)` near `θ'` and `g(θ')` near `θ`. Let `J` be the dominant index of `f` near `θ` and `J'` the dominant index of `g` near `θ'`. For `c ∈ B` near `θ`, `γ_c = A γ_c ^ (J J')` with a constant `A`, so `J J' = 1` and `J = 1`. The two cases `w(f_1(θ)) < 1` and `w(f_1(θ)) > 1` contradict the equality of the distances, since the value group is archimedean. -/
theorem exists_conjugate_approx [MulArchimedean W.ValueGroup]
    (hB : IsAlgebraicallyMaximalIn B W.valuation)
    (hdense : ∀ (F : IntermediateField k Ω) (t y : Ω), t ∈ henselization W.valuation F →
      y ≠ 0 → ∃ c ∈ F, W.valuation (t - c) < W.valuation y)
    {θ' : Ω} (h : IsCoordinateOver W B L θ) (h' : IsCoordinateOver W B L θ')
    (hiff : ∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) ↔
      ∀ b ∈ B, W.valuation c ≤ W.valuation (θ' - b)) :
    ∃ (P : Polynomial Ω) (y₀ b : Ω),
      (∀ n, P.coeff n ∈ B) ∧ y₀ ≠ 0 ∧ (∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ - b)) ∧
      W.valuation (θ' - P.eval θ) < W.valuation y₀ ∧
      W.valuation ((hasseDeriv 1 P).eval θ) = 1 ∧ b ∈ B ∧
      ∀ i, 2 ≤ i → W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1 := by
  classical
  obtain ⟨y₀, hy₀, hy₀d⟩ := h.distance
  have hy₀d' : ∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ' - b) := (hiff y₀).1 hy₀d
  have hvy₀ : W.valuation y₀ ≠ 0 := (Valuation.ne_zero_iff _).2 hy₀
  have hγ0 : ∀ c ∈ B, W.valuation (θ - c) ≠ 0 := fun c hc =>
    (Valuation.ne_zero_iff _).2 (IsCoordinateOver.sub_ne_zero_of_mem h hc)
  -- The polynomial `g` with `g(θ')` near `θ`.
  obtain ⟨g, hg, hgθ⟩ := exists_approx (fun t y => hdense _ t y) h' h.mem hy₀
  have hgB : ∀ e ∈ B, W.valuation (θ - g.eval θ') < W.valuation (θ - g.eval e) := fun e he =>
    hgθ.trans_le (hy₀d _ (eval_mem hg he))
  have hge : ∀ e ∈ B, W.valuation (g.eval e - g.eval θ') = W.valuation (θ - g.eval e) := by
    intro e he
    have e1 : g.eval e - g.eval θ' = (θ - g.eval θ') - (θ - g.eval e) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ (hgB e he)]
  obtain ⟨J', -, -, e₀, he₀, hgdom⟩ := exists_dominant h' g ⟨0, B.zero_mem, fun h0 => by
    have h1 := hgB 0 B.zero_mem
    rw [h0] at h1
    exact lt_irrefl _ h1⟩
  obtain ⟨y₁, hy₁, hcont⟩ := exists_continuity (W := W) g θ' hy₀
  -- The polynomial `f` with `f(θ)` near `θ'`.
  obtain ⟨ym, hym0, hym₀, hym₁⟩ : ∃ ym : Ω, ym ≠ 0 ∧ W.valuation ym ≤ W.valuation y₀ ∧
      W.valuation ym ≤ W.valuation y₁ := by
    rcases le_total (W.valuation y₀) (W.valuation y₁) with hle | hle
    · exact ⟨y₀, hy₀, le_rfl, hle⟩
    · exact ⟨y₁, hy₁, hle, le_rfl⟩
  obtain ⟨f, hf, hfθ⟩ := exists_approx (fun t y => hdense _ t y) h h'.mem hym0
  have hfθ₀ : W.valuation (θ' - f.eval θ) < W.valuation y₀ := hfθ.trans_le hym₀
  have hfB : ∀ c ∈ B, W.valuation (θ' - f.eval θ) < W.valuation (θ' - f.eval c) := fun c hc =>
    hfθ₀.trans_le (hy₀d' _ (eval_mem hf hc))
  have hfc : ∀ c ∈ B, W.valuation (f.eval c - f.eval θ) = W.valuation (θ' - f.eval c) := by
    intro c hc
    have e1 : f.eval c - f.eval θ = (θ' - f.eval θ) - (θ' - f.eval c) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ (hfB c hc)]
  have hfd : ∀ d ∈ B, W.valuation (f.eval θ - d) = W.valuation (θ' - d) := by
    intro d hd
    have e1 : f.eval θ - d = (θ' - d) - (θ' - f.eval θ) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ (hfθ₀.trans_le (hy₀d' d hd))]
  -- The polynomial `R = g ∘ f - X` is small at `θ`.
  have hR : W.valuation ((g.comp f - X).eval θ) < W.valuation y₀ := by
    rw [eval_sub, eval_comp, eval_X]
    have e1 : g.eval (f.eval θ) - θ = (g.eval (f.eval θ) - g.eval θ') - (θ - g.eval θ') := by
      ring
    rw [e1]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt (hcont _ ?_) hgθ)
    rw [Valuation.map_sub_swap]
    exact hfθ.trans_le hym₁
  obtain ⟨aR, haR, hRtail⟩ := exists_eval_sub_le hB h (f := g.comp f - X)
    (coeff_sub_mem (coeff_comp_mem hf hg) coeff_X_mem) B.zero_mem
  have hiv : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - aR) →
      W.valuation (θ - g.eval (f.eval c)) = W.valuation (θ - c) := by
    intro c hc hle
    have h1 := hRtail c hle
    rw [sub_zero] at h1
    have hRc : W.valuation ((g.comp f - X).eval c) < W.valuation (θ - c) := by
      have e1 : (g.comp f - X).eval c =
          ((g.comp f - X).eval c - (g.comp f - X).eval θ) + (g.comp f - X).eval θ := by ring
      rw [e1]
      exact ((Valuation.map_add _ _ _).trans_lt (max_lt (h1.trans_lt hR) hR)).trans_le
        (hy₀d c hc)
    rw [eval_sub, eval_comp, eval_X] at hRc
    have e1 : θ - g.eval (f.eval c) = (θ - c) - (g.eval (f.eval c) - c) := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_left _ hRc]
  -- The dominant index of `f` at `θ`.
  obtain ⟨J, -, hJ0, c₀, hc₀, hfdom⟩ := exists_dominant h f ⟨0, B.zero_mem, fun h0 => by
    have h1 := hfB 0 B.zero_mem
    rw [h0] at h1
    exact lt_irrefl _ h1⟩
  obtain ⟨ae, hae, hetail⟩ := exists_eval_sub_le hB h hf he₀
  obtain ⟨c₁, hc₁, h1₀, h1R⟩ := exists_le_le (W := W) (θ := θ) hc₀ haR
  obtain ⟨cA, hcA, hA1, hAe⟩ := exists_le_le (W := W) (θ := θ) hc₁ hae
  have hcA₀ := hA1.trans h1₀
  have hcAR := hA1.trans h1R
  -- The values near `θ`.
  have htail : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - cA) →
      W.valuation (θ' - f.eval c) =
        W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J ∧
      W.valuation (θ - c) =
        W.valuation ((hasseDeriv J' g).eval θ') * W.valuation (θ' - f.eval c) ^ J' := by
    intro c hc hle
    have h1 : W.valuation (θ' - f.eval c) =
        W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J := by
      rw [← hfc c hc]
      exact (hfdom c hc (hle.trans hcA₀)).2
    refine ⟨h1, ?_⟩
    have hfcB := eval_mem hf hc
    have h2 : W.valuation (θ' - f.eval c) ≤ W.valuation (θ' - e₀) := by
      rw [← hfc c hc, ← hfd e₀ he₀]
      exact hetail c (hle.trans hAe)
    have h3 := (hgdom _ hfcB h2).2
    rw [hge _ hfcB, hiv c hc (hle.trans hcAR)] at h3
    exact h3
  -- `J = 1`.
  obtain ⟨cB, hcB, hcBlt⟩ := IsCoordinateOver.exists_lt h hcA
  have hJJ : J * J' = 1 := by
    have key : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - cA) →
        W.valuation (θ - c) = (W.valuation ((hasseDeriv J' g).eval θ') *
          W.valuation ((hasseDeriv J f).eval θ) ^ J') * W.valuation (θ - c) ^ (J * J') := by
      intro c hc hle
      obtain ⟨h1, h2⟩ := htail c hc hle
      calc W.valuation (θ - c)
          = W.valuation ((hasseDeriv J' g).eval θ') * W.valuation (θ' - f.eval c) ^ J' := h2
        _ = W.valuation ((hasseDeriv J' g).eval θ') *
              (W.valuation ((hasseDeriv J f).eval θ) * W.valuation (θ - c) ^ J) ^ J' := by
            rw [h1]
        _ = _ := by
            rw [mul_pow, ← pow_mul]
            ac_rfl
    exact eq_one_of_eq_mul_pow (hγ0 cA hcA) (hγ0 cB hcB) hcBlt.ne' (key cA hcA le_rfl)
      (key cB hcB hcBlt.le)
  have hJ : J = 1 := Nat.eq_one_of_mul_eq_one_right hJJ
  subst hJ
  have hA0 : W.valuation ((hasseDeriv 1 f).eval θ) ≠ 0 := (Valuation.ne_zero_iff _).2 hJ0
  have hlin : ∀ c ∈ B, W.valuation (θ - c) ≤ W.valuation (θ - cA) →
      W.valuation (θ' - f.eval c) = W.valuation ((hasseDeriv 1 f).eval θ) * W.valuation (θ - c) :=
    fun c hc hle => by rw [(htail c hc hle).1, pow_one]
  -- `w(f_1(θ)) = 1`.
  have hA1' : W.valuation ((hasseDeriv 1 f).eval θ) = 1 := by
    rcases lt_trichotomy (W.valuation ((hasseDeriv 1 f).eval θ)) 1 with hlt | heq | hgt
    · exfalso
      obtain ⟨γ₀, ⟨c₂, hc₂, rfl⟩, hγ₀⟩ := exists_mul_le_of_lt_one
        (Γ := {γ | ∃ c ∈ B, γ = W.valuation (θ - c)}) hvy₀
        (by rintro γ ⟨c, hc, rfl⟩; exact hy₀d c hc) ⟨cA, hcA, rfl⟩ hlt
      obtain ⟨c₃, hc₃, h32, h3A⟩ := exists_le_le (W := W) (θ := θ) hc₂ hcA
      have hlb : ∀ b ∈ B, W.valuation (θ' - f.eval c₃) ≤ W.valuation (θ - b) := by
        intro b hb
        rw [hlin c₃ hc₃ h3A, mul_comm]
        exact (mul_le_mul' h32 le_rfl).trans (hγ₀ _ ⟨b, hb, rfl⟩)
      obtain ⟨b', hb', hlt'⟩ := IsCoordinateOver.exists_lt h' (eval_mem hf hc₃)
      exact absurd ((hiff _).1 hlb b' hb') (not_le.2 hlt')
    · exact heq
    · exfalso
      obtain ⟨γ₀, ⟨d₀, hd₀, rfl⟩, hγ₀⟩ := exists_mul_le_of_lt_one
        (Γ := {γ | ∃ e ∈ B, γ = W.valuation (θ' - e)}) hvy₀
        (by rintro γ ⟨e, he, rfl⟩; exact hy₀d' e he) ⟨0, B.zero_mem, rfl⟩
        (inv_lt_one_of_one_lt₀ hgt)
      have hu₀ : ∀ b ∈ B,
          W.valuation ((θ' - d₀) / (hasseDeriv 1 f).eval θ) ≤ W.valuation (θ - b) := by
        refine (hiff _).2 fun b hb => ?_
        rw [map_div₀, div_eq_mul_inv]
        exact hγ₀ _ ⟨b, hb, rfl⟩
      obtain ⟨ad, had, hdtail⟩ := exists_eval_sub_le hB h hf hd₀
      obtain ⟨c₄, hc₄, h4d, h4A⟩ := exists_le_le (W := W) (θ := θ) had hcA
      obtain ⟨c₅, hc₅, h54⟩ := IsCoordinateOver.exists_lt h hc₄
      have hup : W.valuation ((hasseDeriv 1 f).eval θ) * W.valuation (θ - c₄) ≤
          W.valuation (θ' - d₀) := by
        rw [← hlin c₄ hc₄ h4A, ← hfc c₄ hc₄, ← hfd d₀ hd₀]
        exact hdtail c₄ h4d
      have hlow : W.valuation (θ' - d₀) ≤
          W.valuation ((hasseDeriv 1 f).eval θ) * W.valuation (θ - c₅) := by
        have h1 := hu₀ c₅ hc₅
        rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hA0)] at h1
        rw [mul_comm]
        exact h1
      exact lt_irrefl _ (hlow.trans_lt
        ((mul_lt_mul_of_pos_left h54 (zero_lt_iff.2 hA0)).trans_le hup))
  refine ⟨f, y₀, cA, hf, hy₀, hy₀d, hfθ₀, hA1', hcA, fun i hi => ?_⟩
  have hd := (hfdom cA hcA hcA₀).1 i (by omega) (by omega)
  rw [hA1', one_mul, pow_one] at hd
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 + 1 := ⟨i - 2, by omega⟩
  rw [show m + 1 + 1 - 1 = m + 1 by omega]
  rw [pow_succ, ← mul_assoc] at hd
  exact lt_of_mul_lt_mul_right (hd.trans_eq (one_mul _).symm) zero_le

end Coordinate

/-! ### The hypotheses of the tame descent -/

section Main

/-- **The swap over an algebraically maximal base** (Volume 9, Lemma 4.5.10 of the handbook, for `β_1 = 0`, as used in Lemma 5.4.11). The hypothesis `Singularity.T2TameDescent.SwapCoordinate p r` holds for each `p` and `r`. -/
theorem swapCoordinate_holds (p r : ℕ) : T2TameDescent.SwapCoordinate.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W _ B L θ P b hB h hP hP1 hb hPi
  exact isCoordinateOver_eval hB h hP hP1 hb hPi

/-- **The approximation of a conjugate over an algebraically maximal base** (Volume 9, Lemmas 4.5.8 and 4.5.11 of the handbook, as used in Lemma 5.4.11). The hypothesis `Singularity.T2TameDescent.ConjugateApproximation p r` holds for each `p` and `r`. The density is `Singularity.T2Assembly.exists_valuation_sub_lt`, and the value group is archimedean by `Singularity.T2UnionMaximal.mulArchimedean_of_isT2Setting`. -/
theorem conjugateApproximation_holds (p r : ℕ) :
    T2TameDescent.ConjugateApproximation.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS B L θ θ' hB h h' hiff
  have := T2UnionMaximal.mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := Units.mulArchimedean_iff.1 this
  exact exists_conjugate_approx hB (fun F t y ht hy => T2Assembly.exists_valuation_sub_lt hS F ht hy)
    h h' hiff

/-- **The tame descent over the union base** (hypothesis B7 of Target T2, Volume 9, Proposition 5.4.12 of the handbook, with Lemma 5.4.11). For a prime `p`, the hypothesis `Singularity.T2Assembly.TameDescent p r` holds. -/
theorem tameDescent_holds (p r : ℕ) [Fact p.Prime] : T2Assembly.TameDescent.{u} p r :=
  T2TameDescent.tameDescent_of_prime Fact.out (conjugateApproximation_holds p r)
    (swapCoordinate_holds p r)

end Main

end T2ConjugateSwap

end Singularity
