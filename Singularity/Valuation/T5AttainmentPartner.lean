/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingHAttained

/-!
# Attainment decides the partner: the tie hypothesis and the threshold of the other frame

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4. It formalizes the core of Theorem 9.68.1 and Lemma 9.68.11 of Section 9.68 of the handbook (attainment decides the partner). It uses the frames of `Singularity.T5FrameSuprema`, the weights of `Singularity.T5DominantCounterexample`, the bound (I) and Theorem 9.35.20 of `Singularity.T5FrameClassification`, and Setting H of `Singularity.T5SettingHAttained`.

The valuation is an abstract additive valuation `ν : AddValuation Ω (WithTop ℝ)` on a field `Ω` of characteristic `p`. A frame `(B, L, W)` with the distance `λ` is `IsFrame ν B L W lam`. The weight `w_i(F) = ν(F^[i](W)) + iλ` is `weight ν lam W F i`, `μ_F` is `minWeight ν lam W F`, and `M(F)` is `dominantSet ν lam W F`.

## Main results

* **Theorem 9.68.1, Steps 2 to 4.** `le_nsmul_weight` is Step 3: if `F' = F₁ - C + P + C ^ p`, `D < 0`, `w_i(F₁) > D` for `i ≥ 2`, `w_i(P) > D` for `i ≥ 1` and `w_i(F') ≥ D` for `i ≥ 1`, then `p w_k(C) ≥ D` for each `k ≥ 1`. `tie_core` is Step 4: each index `j ≥ 2` with `w_j(F') = D` has `p ∣ j`, `p w_{j/p}(C) = D` and `β_j(F') = p β_{j/p}(C)`.
* **Theorem 9.68.1 in a frame.** `tie_of_comparison`: let `(B, L, W)` be a frame, `D < 0`, and let `F' ∈ B[X]` have `μ_{F'} = D`. If Steps 0 and 1 of the proof give the data `ComparisonData`, then there is `C ∈ B[X]` such that each `j ∈ M(F')` with `j ≥ 2` has `p ∣ j`, `p w_{j/p}(C) = D` and `β_j(F') = p β_{j/p}(C)`, and `β_j(F') ∈ pΓ` (`IsNsmulValue`). The bound `w_i(P) > D` comes from Proposition 9.26.6, which is the field `dist_eq` of a frame (`lt_weight_of_lt_val`).
* **Lemma 9.68.11 (the threshold of the other frame).** `xi_lt_chi_of_eq` is the core: if `p δ = ν(a) + λ` and `a ≠ 0` is the coefficient of `W' ^ p` in `a₁'`, then the bound (I) in the other frame gives `ν(ϑ + a₁') + λ < p(δ + λ')`. `xi_lt_chi` adds Theorem 9.35.20 with its lower bound `OddWeightLowerBound`. `xi₁_lt_chi₂` is part 1 (`ξ₁ < χ₂`), and `xi₂_lt_chi₁` is part 2 (`ξ₂ < χ₁`).
* **Lemma 9.68.11 in Setting H.** `xi₁_lt_chi₂_independent` and `xi₂_lt_chi₁_settingH` are parts 1 and 2 with no lower bound as a hypothesis. Part 1 uses `nsmul_dist_eq_independent`, and part 2 uses `nsmul_dist_eq_hK0` with the condition (H).

## The choices

* The frame axioms that are not in Lean are the fields of `IsFrame` of `Singularity.T5FrameSuprema`.
* Steps 0 and 1 of the proof of Theorem 9.68.1 are the named proposition `ComparisonData`. They need Proposition 9.42.1, Lemma 9.26.10 and Lemma 4.2.19 of the handbook (the t-coordinate `W'` of the class, the representative `F₁(W)` with `M(F₁) = {1}`, and the Artin-Schreier difference `F'(W) - F₁(W) = ℘(c)`). The named proposition asks for `F₁, C, P ∈ B[X]` with `F' = F₁ - C + P + C ^ p`, `w_i(F₁) > D` for `i ≥ 2` and `ν(P(W)) > D`. In the handbook `ν(P(W)) = κ > 0 > D`. This is a definition of a proposition, not an axiom.
* Lemma 9.68.11 is stated for two abstract frames `(B, N, W)` and `(B', N, W')` with `B' ≤ N`. Part 1 takes `F₁ = (B₂, N₂, t₁)` and `F₂ = (N₁, N₂, t₂)`. Part 2 swaps the frames. The data are those of `T5FrameClassification.gamma_add_pos`: `u'' = h + a t₁ + e t₁ ^ p = η₂ ^ p` and `u' = h' + b t₂ + e' t₂ ^ p = η₁ ^ p`, `a₁' = r' + c' t₂ + a t₂ ^ p` and `a₁'' = r + c t₁ + b t₁ ^ p`. For the nine term family, `a = c_{1p}` and `b = c_{p1}`.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* Steps 0 and 1 of the proof of Theorem 9.68.1 are the hypothesis `ComparisonData`. The t-coordinate (Lemma 9.26.10, parts 2 and 3) and Lemma 4.2.19 are not in Lean.
* Corollaries 9.68.2 to 9.68.5 are not formalized. They need Proposition 9.32.3, Lemma 9.32.2 and the top-index peeling with Remark 9.52.6.
* Part B of Section 9.68 and Theorems 9.68.12 and 9.68.13 and Proposition 9.68.14 are not formalized.

## References

* The handbook, Volume 9, Section 9.68 (Theorem 9.68.1, Lemma 9.68.11), Section 9.35 (Theorems 9.35.15 and 9.35.20), Section 9.26 (Proposition 9.26.6) and Section 9.36 (the bound (Str)).
* The OPEN-A research notes and the referee report on them.
* The plan of Target T5 (issue #678).
-/

open Polynomial

namespace Singularity

namespace T5AttainmentPartner

open T5FrameSuprema T5FrameClassification T5DominantCounterexample T5SettingH T5SettingHAttained

/-! ### Theorem 9.68.1 -/

section Tie

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] {lam : ℝ} {W : Ω}

omit [CharP Ω p] in
/-- If `D < 0` and `D ≤ p x`, then `D < x`. This is `x ≥ D / p > D`. -/
theorem lt_of_le_nsmul {D : ℝ} (hD : D < 0) {x : WithTop ℝ} (h : (D : WithTop ℝ) ≤ p • x) :
    (D : WithTop ℝ) < x := by
  induction x using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top D
  | coe r =>
    rw [← coe_mul_eq_nsmul, WithTop.coe_le_coe] at h
    rw [WithTop.coe_lt_coe]
    by_contra hr
    have hr' : r ≤ D := not_lt.1 hr
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    have := mul_le_mul_of_nonpos_right hp2 (hr'.trans hD.le)
    linarith

omit hp [CharP Ω p] in
/-- The weights of `F₁ - C + P` are greater than `D` where the three weights are. -/
theorem lt_weight_sub_add {F₁ C P : Polynomial Ω} {D : WithTop ℝ} {i : ℕ}
    (h₁ : D < weight ν lam W F₁ i) (hC : D < weight ν lam W C i) (hP : D < weight ν lam W P i) :
    D < weight ν lam W (F₁ - C + P) i := by
  refine lt_of_lt_of_le (lt_min ?_ hP) (weight_add _ _ i)
  rw [sub_eq_add_neg]
  exact lt_of_lt_of_le (lt_min h₁ (by rwa [weight_neg])) (weight_add _ _ i)

/-- **Theorem 9.68.1, Step 3.** Let `F' = F₁ - C + P + C ^ p` and `D < 0`. Let `w_i(F₁) > D` for `i ≥ 2`, `w_i(P) > D` for `i ≥ 1`, and `w_i(F') ≥ D` for `i ≥ 1`. Then `p w_k(C) ≥ D` for each `k ≥ 1`. The proof is a descending induction on `k`: at the index `p k > k`, only the term `(C ^ p)^[p k]` can have a weight below `D`. -/
theorem le_nsmul_weight {F' F₁ C P : Polynomial Ω} {D : ℝ} (hD : D < 0)
    (h₁ : ∀ i, 2 ≤ i → (D : WithTop ℝ) < weight ν lam W F₁ i)
    (hP : ∀ i, 1 ≤ i → (D : WithTop ℝ) < weight ν lam W P i)
    (hF' : ∀ i, 1 ≤ i → (D : WithTop ℝ) ≤ weight ν lam W F' i)
    (hdec : F' = F₁ - C + P + C ^ p) {k : ℕ} (hk : 1 ≤ k) :
    (D : WithTop ℝ) ≤ p • weight ν lam W C k := by
  have hp2 := hp.out.two_le
  have key : ∀ m k, 1 ≤ k → C.natDegree < k + m → (D : WithTop ℝ) ≤ p • weight ν lam W C k := by
    intro m
    induction m with
    | zero =>
      intro k _ hk
      rw [weight_eq_top_of_natDegree_lt (by omega), nsmul_top_eq hp.out.ne_zero]
      exact le_top
    | succ m ih =>
      intro k hk1 hk
      have hpk : k + 1 ≤ p * k := by nlinarith
      have hIH := ih (p * k) (by omega) (by omega)
      have hS := lt_weight_sub_add (h₁ _ (by omega)) (lt_of_le_nsmul hD hIH) (hP _ (by omega))
      by_contra hlt
      have hlt' := not_le.1 hlt
      have hF'pk := hF' (p * k) (by omega)
      rw [hdec, weight_add_eq_right (by rw [weight_pow_char_mul]; exact hlt'.trans hS),
        weight_pow_char_mul] at hF'pk
      exact absurd hF'pk (not_le.2 hlt')
  exact key (C.natDegree + 1) k hk (by omega)

/-- **Theorem 9.68.1, Step 4.** In the setting of `le_nsmul_weight`, let `j ≥ 2` with `w_j(F') = D`. Then `p ∣ j`, `p w_{j/p}(C) = D`, and `β_j(F') = p β_{j/p}(C)`: the term `(C ^ p)^[j]` is the unique term of least value. -/
theorem tie_core {F' F₁ C P : Polynomial Ω} {D : ℝ} (hD : D < 0)
    (h₁ : ∀ i, 2 ≤ i → (D : WithTop ℝ) < weight ν lam W F₁ i)
    (hP : ∀ i, 1 ≤ i → (D : WithTop ℝ) < weight ν lam W P i)
    (hF' : ∀ i, 1 ≤ i → (D : WithTop ℝ) ≤ weight ν lam W F' i)
    (hdec : F' = F₁ - C + P + C ^ p) {j : ℕ} (hj : 2 ≤ j) (hjD : weight ν lam W F' j = D) :
    p ∣ j ∧ p • weight ν lam W C (j / p) = D ∧
      ν ((hasseDeriv j F').eval W) = p • ν ((hasseDeriv (j / p) C).eval W) := by
  have h3 : ∀ k, 1 ≤ k → (D : WithTop ℝ) ≤ p • weight ν lam W C k :=
    fun k hk => le_nsmul_weight hD h₁ hP hF' hdec hk
  have hS : (D : WithTop ℝ) < weight ν lam W (F₁ - C + P) j :=
    lt_weight_sub_add (h₁ j hj) (lt_of_le_nsmul hD (h3 j (by omega))) (hP j (by omega))
  have hdvd : p ∣ j := by
    by_contra hpj
    have hadd := weight_add (ν := ν) (Λ := lam) (T := W) (F₁ - C + P) (C ^ p) j
    rw [← hdec, weight_pow_char_of_not_dvd _ hpj, min_eq_left le_top, hjD] at hadd
    exact absurd hS (not_lt.2 hadd)
  obtain ⟨k, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left k hp.out.pos]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have heq : p • weight ν lam W C k = D := by
    refine le_antisymm ?_ (h3 k hk1)
    by_contra hgt
    have hadd := weight_add (ν := ν) (Λ := lam) (T := W) (F₁ - C + P) (C ^ p) (p * k)
    rw [← hdec, weight_pow_char_mul, hjD] at hadd
    exact absurd (lt_min hS (not_le.1 hgt)) (not_lt.2 hadd)
  refine ⟨dvd_mul_right p k, heq, ?_⟩
  have hw : weight ν lam W F' (p * k) = weight ν lam W (C ^ p) (p * k) := by
    rw [hdec, weight_add_eq_right]
    rw [weight_pow_char_mul, heq]
    exact hS
  rw [weight, weight, eval_hasseDeriv_pow_char, ite_eq_left (dvd_mul_right p k),
    Nat.mul_div_cancel_left k hp.out.pos, AddValuation.map_pow] at hw
  exact WithTop.add_right_cancel WithTop.coe_ne_top hw

omit hp [CharP Ω p] in
/-- **Theorem 9.68.1, the bound of Step 1.** In a frame `(B, L, W)`, let `P ∈ B[X]` with `ν(P(W)) > D`. Then `w_i(P) > D` for each `i ≥ 1`. If `P` is not constant, Proposition 9.26.6 (the field `dist_eq` of a frame) gives `μ_P = dist(P(W), B) ≥ ν(P(W))`, since `0 ∈ B`. -/
theorem lt_weight_of_lt_val {B L : Subfield Ω} (hF : IsFrame ν B L W lam) {P : Polynomial Ω}
    (hPB : P ∈ coeffs B) {D : WithTop ℝ} (hPv : D < ν (P.eval W)) {i : ℕ} (hi : 1 ≤ i) :
    D < weight ν lam W P i := by
  by_cases hdeg : 0 < P.natDegree
  · have hmem : ν (P.eval W) ∈ valSet ν B (P.eval W) := ⟨0, zero_mem B, by rw [sub_zero]⟩
    exact hPv.trans_le (((hF.dist_eq P hPB hdeg).1 hmem).trans (minWeight_le hi))
  · rw [weight_eq_top_of_natDegree_lt (by omega)]
    exact hPv.trans_le le_top

/-- **Steps 0 and 1 of the proof of Theorem 9.68.1, as a proposition.** There are `F₁, C, P ∈ B[X]` with `F' = F₁ - C + P + C ^ p`, `w_i(F₁) > D` for `i ≥ 2` and `ν(P(W)) > D`. In the handbook `F₁(W)` is close to a t-coordinate `W'` in the class, so `M(F₁) = {1}` and `μ_{F₁} = D` (Step 0). The polynomial `C` approximates `c` with `F'(W) - F₁(W) = ℘(c)`, and `P(W) = ℘(c - C(W))` has the value `κ > 0` (Step 1). This is a definition of a proposition, not an axiom. -/
def ComparisonData (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (lam : ℝ) (W : Ω) (B : Subfield Ω)
    (D : ℝ) (F' : Polynomial Ω) : Prop :=
  ∃ F₁ ∈ coeffs B, ∃ C ∈ coeffs B, ∃ P ∈ coeffs B, F' = F₁ - C + P + C ^ p ∧
    (∀ i, 2 ≤ i → (D : WithTop ℝ) < weight ν lam W F₁ i) ∧ (D : WithTop ℝ) < ν (P.eval W)

/-- **Theorem 9.68.1 (a t-coordinate forces the tie hypothesis), from Steps 0 and 1.** Let `(B, L, W)` be a frame, `D < 0`, and let `F'` be a polynomial with `μ_{F'} = D`. If Steps 0 and 1 give the data `ComparisonData`, then there is `C ∈ B[X]` with this property: each `j ∈ M(F')` with `j ≥ 2` has `p ∣ j`, `p w_{j/p}(C) = D`, `β_j(F') = p β_{j/p}(C)`, and `β_j(F') ∈ pΓ`, where `Γ` is the value group of `L`. So `F'` satisfies (P-all). -/
theorem tie_of_comparison {B L : Subfield Ω} (hF : IsFrame ν B L W lam) {D : ℝ} (hD : D < 0)
    {F' : Polynomial Ω} (hμ : minWeight ν lam W F' = D) (hcmp : ComparisonData ν p lam W B D F') :
    ∃ C ∈ coeffs B, ∀ j ∈ dominantSet ν lam W F', 2 ≤ j →
      p ∣ j ∧ p • weight ν lam W C (j / p) = D ∧
        ν ((hasseDeriv j F').eval W) = p • ν ((hasseDeriv (j / p) C).eval W) ∧
        IsNsmulValue ν p L (ν ((hasseDeriv j F').eval W)) := by
  obtain ⟨F₁, -, C, hC, P, hPB, hdec, h₁, hPv⟩ := hcmp
  have hP : ∀ i, 1 ≤ i → (D : WithTop ℝ) < weight ν lam W P i :=
    fun i hi => lt_weight_of_lt_val hF hPB hPv hi
  have hF' : ∀ i, 1 ≤ i → (D : WithTop ℝ) ≤ weight ν lam W F' i :=
    fun i hi => hμ ▸ minWeight_le hi
  refine ⟨C, hC, fun j hjM hj => ?_⟩
  have hjD : weight ν lam W F' j = D := hjM.2.2.trans hμ
  obtain ⟨hdvd, heq, hval⟩ := tie_core hD h₁ hP hF' hdec hj hjD
  refine ⟨hdvd, heq, hval, ⟨_, ?_, hval.symm⟩⟩
  exact eval_mem_of_mem_coeffs (coeffs_mono hF.le (hasseDeriv_mem_coeffs hC _)) hF.mem

end Tie

/-! ### Lemma 9.68.11 -/

section Threshold

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {p : ℕ} [hp : Fact p.Prime]
  [CharP Ω p] [IsAlgClosed Ω]

/-- **Lemma 9.68.11, the core.** Let `(B', N, W')` be a frame with the distance `λ'`, let `ϑ ^ p = h' + b W' + e' W' ^ p` and `a₁' = r' + c' W' + a W' ^ p` with `h', b, e', r', c', a ∈ B'` and `a ≠ 0`. If `p δ = ν(a) + λ`, then `ν(ϑ + a₁') + λ < p(δ + λ')`. The proof is the bound (I) of Theorem 9.35.15 in the frame `(B', N, W')`: `ν(ϑ + a₁') < ν(a) + pλ'`. -/
theorem xi_lt_chi_of_eq {B' N : Subfield Ω} {W' : Ω} {lam lam' : ℝ}
    (hF' : IsFrame ν B' N W' lam') {a : Ω} (ha : a ∈ B') (ha0 : a ≠ 0) {h' b e' r' c' η : Ω}
    (hh' : h' ∈ B') (hb : b ∈ B') (he' : e' ∈ B') (hr' : r' ∈ B') (hc' : c' ∈ B')
    (hη : η ^ p = h' + b * W' + e' * W' ^ p) {δ : ℝ} (hδ : p • (δ : WithTop ℝ) = ν a + lam) :
    ν (η + (r' + c' * W' + a * W' ^ p)) + lam < p • ((δ : WithTop ℝ) + lam') := by
  have hI := val_add_lt hF' hh' hb he' hr' hc' ha ha0 hη
  rw [smul_add, hδ, ← coe_mul_eq_nsmul, add_right_comm (ν a)]
  exact WithTop.add_lt_add_right WithTop.coe_ne_top hI

/-- **Lemma 9.68.11, from Theorem 9.35.20.** Let `(B, N, W)` and `(B', N, W')` be frames with `B' ≤ N`. In the first frame let `η ^ p = h + a W + e W ^ p` with `h, a, e ∈ B`, and let `δ = dist(η, B')` be finite and not attained, with the lower bound of Theorem 9.35.20. In the second frame let `ϑ ^ p = h' + b W' + e' W' ^ p` and `a₁' = r' + c' W' + a W' ^ p` with coefficients in `B'`. Then `ξ = ν(ϑ + a₁') + λ < p(δ + λ') = χ'`. -/
theorem xi_lt_chi {B B' N : Subfield Ω} {W W' : Ω} {lam lam' : ℝ}
    (hF : IsFrame ν B N W lam) (hF' : IsFrame ν B' N W' lam') (hB' : B' ≤ N) {h a e η : Ω}
    (hh : h ∈ B) (ha : a ∈ B) (he : e ∈ B) (hη : η ^ p = h + a * W + e * W ^ p) {δ : ℝ}
    (hδ : IsLUB (valSet ν B' η) (δ : WithTop ℝ)) (hna : ∀ c ∈ B', ν (η - c) ≠ δ)
    (hlb : OddWeightLowerBound ν p B' η (ν a + lam)) (ha' : a ∈ B') {h' b e' r' c' ϑ : Ω}
    (hh' : h' ∈ B') (hb : b ∈ B') (he' : e' ∈ B') (hr' : r' ∈ B') (hc' : c' ∈ B')
    (hϑ : ϑ ^ p = h' + b * W' + e' * W' ^ p) :
    ν (ϑ + (r' + c' * W' + a * W' ^ p)) + lam < p • ((δ : WithTop ℝ) + lam') := by
  obtain ⟨ha0, heq, -⟩ := nsmul_dist_eq hF hB' hh ha he hη hδ hna hlb
  exact xi_lt_chi_of_eq hF' ha' ha0 hh' hb he' hr' hc' hϑ heq

variable {B₂ N₁ N₂ : Subfield Ω} {t₁ t₂ : Ω} {lam₁ lam₂ : ℝ}

/-- **Lemma 9.68.11, part 1.** Let `F₁ = (B₂, N₂, t₁)` and `F₂ = (N₁, N₂, t₂)` be frames with `N₁ ≤ N₂`. Let `u'' = η₂ ^ p = h + a t₁ + e t₁ ^ p` with `h, a, e ∈ B₂`, and let `δ₂ = dist(η₂, N₁)` be finite and not attained, with the lower bound of Theorem 9.35.20. Let `u' = η₁ ^ p = h' + b t₂ + e' t₂ ^ p` and `a₁' = r' + c' t₂ + a t₂ ^ p` with coefficients in `N₁`. Then `ξ₁ = ν(η₁ + a₁') + λ₁ < χ₂ = p(δ₂ + λ₂)`. -/
theorem xi₁_lt_chi₂ (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂)
    (hN₁ : N₁ ≤ N₂) {h a e η₂ : Ω} (hh : h ∈ B₂) (ha₁ : a ∈ B₂) (he : e ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p) {δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hna₂ : ∀ c ∈ N₁, ν (η₂ - c) ≠ δ₂)
    (hlb₂ : OddWeightLowerBound ν p N₁ η₂ (ν a + lam₁)) (ha₂ : a ∈ N₁) {h' b e' r' c' η₁ : Ω}
    (hh' : h' ∈ N₁) (hb₂ : b ∈ N₁) (he' : e' ∈ N₁) (hr' : r' ∈ N₁) (hc' : c' ∈ N₁)
    (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) :
    ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁ < p • ((δ₂ : WithTop ℝ) + lam₂) :=
  xi_lt_chi hF₁ hF₂ hN₁ hh ha₁ he hη₂ hδ₂ hna₂ hlb₂ ha₂ hh' hb₂ he' hr' hc' hη₁

/-- **Lemma 9.68.11, part 2.** This is part 1 with the frames swapped. Let `u' = η₁ ^ p = h' + b t₂ + e' t₂ ^ p` with `h', b, e' ∈ N₁`, and let `δ₁ = dist(η₁, B₂)` be finite and not attained, with the lower bound of Theorem 9.35.20. Let `u'' = η₂ ^ p = h + a t₁ + e t₁ ^ p` and `a₁'' = r + c t₁ + b t₁ ^ p` with coefficients in `B₂`. Then `ξ₂ = ν(η₂ + a₁'') + λ₂ < χ₁ = p(δ₁ + λ₁)`. -/
theorem xi₂_lt_chi₁ (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁) (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂)
    (hB₂ : B₂ ≤ N₂) {h' b e' η₁ : Ω} (hh' : h' ∈ N₁) (hb₂ : b ∈ N₁) (he' : e' ∈ N₁)
    (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) {δ₁ : ℝ}
    (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ)) (hna₁ : ∀ c ∈ B₂, ν (η₁ - c) ≠ δ₁)
    (hlb₁ : OddWeightLowerBound ν p B₂ η₁ (ν b + lam₂)) (hb₁ : b ∈ B₂) {h a e r c η₂ : Ω}
    (hh : h ∈ B₂) (ha₁ : a ∈ B₂) (he : e ∈ B₂) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p) :
    ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂ < p • ((δ₁ : WithTop ℝ) + lam₁) :=
  xi_lt_chi hF₂ hF₁ hB₂ hh' hb₂ he' hη₁ hδ₁ hna₁ hlb₁ hb₁ hh ha₁ he hr hc hη₂

end Threshold

/-! ### Lemma 9.68.11 in Setting H -/

section SettingH

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [hp : Fact p.Prime] [IsAlgClosed k]
  {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  {ν : AddValuation Ω (WithTop ℝ)} {B₂ N₁ N₂ : Subfield Ω} {t₁ t₂ : Ω} {lam₁ lam₂ : ℝ}

/-- **Lemma 9.68.11, part 1, in Setting H.** Take the frames and the hypotheses of `nsmul_dist_eq_independent`: `h(K₀) ≤ N₁ ⊓ B₂`, `N₁ ≤ H`, `t₁ ∈ N₁`, `t₁` a t-element over `h(K₀)`, the condition (H) `dist(t₂, h(K₀)) = λ₂`, and each element of `B₂` algebraic over `h(K₀)(t₂)`. Let `u'' = η₂ ^ p = h + a t₁ + e t₁ ^ p` with `h, a, e ∈ h(K₀)`, and let `δ₂ = dist(η₂, N₁)` be finite and not attained. Let `u' = η₁ ^ p = h' + b t₂ + e' t₂ ^ p` and `a₁' = r' + c' t₂ + a t₂ ^ p` with coefficients in `N₁`. Then `ξ₁ < χ₂`. No hypothesis on the frame `F₂` beyond (H) is needed. -/
theorem xi₁_lt_chi₂_independent (S : SettingH k Γ Ω ν) (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁)
    (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hN₁ : N₁ ≤ N₂) (hNH : N₁ ≤ S.H) (ht₁ : t₁ ∈ N₁)
    (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂) (hT₁ : IsAPT ν S.hK0 S.hK0 t₁)
    (hH : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    (hB₂ : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0)
    {h a e η₂ : Ω} (hh : h ∈ S.hK0) (ha : a ∈ S.hK0) (he : e ∈ S.hK0)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p) {δ₂ : ℝ}
    (hδ₂ : IsLUB (valSet ν N₁ η₂) (δ₂ : WithTop ℝ)) (hna₂ : ∀ c ∈ N₁, ν (η₂ - c) ≠ δ₂)
    {h' b e' r' c' η₁ : Ω} (hh' : h' ∈ N₁) (hb : b ∈ N₁) (he' : e' ∈ N₁) (hr' : r' ∈ N₁)
    (hc' : c' ∈ N₁) (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) :
    ν (η₁ + (r' + c' * t₂ + a * t₂ ^ p)) + lam₁ < p • ((δ₂ : WithTop ℝ) + lam₂) := by
  obtain ⟨ha0, heq, -⟩ := nsmul_dist_eq_independent S hF₁ hF₂ hN₁ hNH ht₁ hCN hCB hT₁ hH hB₂ hh
    ha he hη₂ hδ₂ hna₂
  exact xi_lt_chi_of_eq hF₂ (hCN ha) ha0 hh' hb he' hr' hc' hη₁ heq

/-- **Lemma 9.68.11, part 2, in Setting H.** Let `F₁ = (B₂, N₂, t₁)` and `F₂ = (N₁, N₂, t₂)` be frames with `B₂ ≤ N₂ ⊓ H`, `t₂ ∈ B₂`, `h(K₀) ≤ N₁ ⊓ B₂` and the condition (H) `dist(t₂, h(K₀)) = λ₂`. Let `u' = η₁ ^ p = h' + b t₂ + e' t₂ ^ p` with `h', b, e' ∈ h(K₀)`, and let `δ₁ = dist(η₁, B₂)` be finite and not attained. Let `u'' = η₂ ^ p = h + a t₁ + e t₁ ^ p` and `a₁'' = r + c t₁ + b t₁ ^ p` with coefficients in `B₂`. Then `ξ₂ < χ₁`. The proof is Theorem 9.35.20 in Setting H (`nsmul_dist_eq_hK0`) in the frame `F₂`. -/
theorem xi₂_lt_chi₁_settingH (S : SettingH k Γ Ω ν) (hF₁ : IsFrame ν B₂ N₂ t₁ lam₁)
    (hF₂ : IsFrame ν N₁ N₂ t₂ lam₂) (hB₂ : B₂ ≤ N₂) (hBH : B₂ ≤ S.H) (ht₂ : t₂ ∈ B₂)
    (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂) (hH : IsLUB (valSet ν S.hK0 t₂) (lam₂ : WithTop ℝ))
    {h' b e' η₁ : Ω} (hh' : h' ∈ S.hK0) (hb : b ∈ S.hK0) (he' : e' ∈ S.hK0)
    (hη₁ : η₁ ^ p = h' + b * t₂ + e' * t₂ ^ p) {δ₁ : ℝ}
    (hδ₁ : IsLUB (valSet ν B₂ η₁) (δ₁ : WithTop ℝ)) (hna₁ : ∀ c ∈ B₂, ν (η₁ - c) ≠ δ₁)
    {h a e r c η₂ : Ω} (hh : h ∈ B₂) (ha : a ∈ B₂) (he : e ∈ B₂) (hr : r ∈ B₂) (hc : c ∈ B₂)
    (hη₂ : η₂ ^ p = h + a * t₁ + e * t₁ ^ p) :
    ν (η₂ + (r + c * t₁ + b * t₁ ^ p)) + lam₂ < p • ((δ₁ : WithTop ℝ) + lam₁) := by
  obtain ⟨hb0, heq, -⟩ := nsmul_dist_eq_hK0 S hF₂ hB₂ (S.K0_le_hK0.trans hCB) hBH ht₂ hCN hH hh'
    hb he' hη₁ hδ₁ hna₁
  exact xi_lt_chi_of_eq hF₁ (hCB hb) hb0 hh ha he hr hc hη₂ heq

end SettingH

end T5AttainmentPartner

end Singularity
