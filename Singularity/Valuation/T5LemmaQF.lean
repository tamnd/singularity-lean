/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.TranscendenceDefectTwo

/-!
# Lemma QF and the proof forms of Lemma 4.6.14 and Proposition 4.6.13, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It proves the computations of Section 9.100 of the handbook (Volume 9, "Property M on the Krasner class for every m") that give the chart part of the choices of Section 4 of the note "tstar". These are the estimates of Lemma 9.100.3 (the proof form of Lemma 4.6.14), the expansion of Lemma 9.100.4 (the proof form of Proposition 4.6.13), and Steps 3, 4 and 7 of the proof of Lemma 9.100.5 (Lemma QF).

All valuations are in multiplicative notation. So the additive statement `ν(x) > c` becomes `v x < γ`, and the least additive value is the largest multiplicative value.

## Main results

* `exists_lt_of_finset`, `exists_approx_lt`: **Lemma 9.100.3, parts 2 and 3.** An element with value below finitely many bounds, from small values or from density.
* `valuation_eval_sub_le`, `valuation_eval_eq`, `valuation_eval_le_of_root`: **Lemma 9.100.3, part 1.** The Taylor estimates that give `ν(Q_i(a)) = ν(s_i)`, `ν(f'(a)) = η_f` and the bound on `ν(f(a))`.
* `exists_leastTerm`, `valuation_eval_le_leastTerm`: **Lemma 9.100.5, Step 4, and Lemma 9.100.4.** The least term `ϖ₀` of the expansion of `J` at `c`, and the bound `ν(J(V₀)) ≥ ν(ϖ₀)`.
* `valuation_theta_lt_one`: **Lemma 9.100.5, the claim of Step 4.** `ν(θ) > 0` for `θ = d Q(c)² / ϖ₀`.
* `hasFiniteDistance_mono`, `exists_step3`: **Lemma 9.100.5, Step 3.** `dist(t₂, K₀) < ∞` gives `d` and `a` with `ν(t₂ - a) > dist` and `ν(d) > dist`.
* `exists_pow_mul_of_natDegree_pos`, `aeval_shift_sub_eq`, `isUnit_aeval_of_mem`: **Lemma 9.100.5, Step 7.** `ρ(Y) = ψ(c₀ + Y) - ψ(c₀) = Y^e ρ₁(Y)` with `e ≥ 1` and `ρ₁(0) ≠ 0`, and `ρ₁(w)` is a unit.
* `sub_mem_of_congr`, `sum_sub_aeval_mem`: **Lemma 9.100.5, Step 7.** The congruence `η₀ ≡ ψ(c₀ + w)` modulo the monomial parameters.
* `le_radical_of_sub_mem`, `step7_le_radical`: **Lemma 9.100.5, Step 7.** `(u, η)` is a system of parameters: the maximal ideal lies in the radical of `(u, η)`.

## References

* The handbook, Volume 9, Section 9.100: Lemmas 9.100.3, 9.100.4 and 9.100.5.
* The research note "cp2m3" of Target T5 and its referee reports "cp2m3-qf" and "s9100".
-/

open Polynomial IsLocalRing

namespace Singularity

namespace T5LemmaQF

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-! ### Lemma 9.100.3, parts 2 and 3: the choices of `d` and `a` -/

section Choice

/-- **Lemma 9.100.3, parts 2 and 3: a choice below finitely many bounds.** Let the values `v d` of the elements `d` with the property `P` be arbitrarily small (in additive notation: arbitrarily large). Then for each finite set `B` of nonzero bounds there is `d` with `P d` and `v d < γ` for each `γ ∈ B`. Part 2 takes `d ∈ E₀` with a large value. Part 3 takes `a ∈ E₀` close to `t` by density. -/
theorem exists_lt_of_finset {S : Type*} (P : S → Prop) (v : S → Γ₀)
    (hsmall : ∀ γ : Γ₀, γ ≠ 0 → ∃ d, P d ∧ v d < γ) (B : Finset Γ₀) (hB : ∀ γ ∈ B, γ ≠ 0) :
    ∃ d, P d ∧ ∀ γ ∈ B, v d < γ := by
  rcases B.eq_empty_or_nonempty with hB0 | hne
  · obtain ⟨d, hd, -⟩ := hsmall 1 one_ne_zero
    exact ⟨d, hd, by simp [hB0]⟩
  · obtain ⟨d, hd, hlt⟩ := hsmall (B.min' hne) (hB _ (B.min'_mem hne))
    exact ⟨d, hd, fun γ hγ => lt_of_lt_of_le hlt (B.min'_le γ hγ)⟩

/-- **Lemma 9.100.3, part 3: the approximation `a` by density.** If `t` lies in the closure of `E` (each ball around `t` meets `E`), then for each finite set `B` of nonzero bounds there is `a ∈ E` with `v(t - a) < γ` for each `γ ∈ B`. -/
theorem exists_approx_lt {K : Type*} [Field K] (v : Valuation K Γ₀) (E : Set K) (t : K)
    (hdense : ∀ γ : Γ₀, γ ≠ 0 → ∃ a ∈ E, v (t - a) < γ) (B : Finset Γ₀)
    (hB : ∀ γ ∈ B, γ ≠ 0) : ∃ a ∈ E, ∀ γ ∈ B, v (t - a) < γ :=
  exists_lt_of_finset (· ∈ E) (fun a => v (t - a)) hdense B hB

end Choice

/-! ### Lemma 9.100.3, part 1: the Taylor estimates -/

section Taylor

variable {K : Type*} [Field K] (v : Valuation K Γ₀)

/-- The Taylor expansion at `α`, without its constant term: `Q(a) - Q(α) = Σ_{j ≥ 1} Q^{[j]}(α) (a - α)^j`. -/
theorem eval_sub_eval_eq_sum (Q : K[X]) (α a : K) :
    Q.eval a - Q.eval α = ∑ j ∈ Finset.range Q.natDegree,
      (taylor α Q).coeff (j + 1) * (a - α) ^ (j + 1) := by
  have h := (taylor_eval α Q (a - α)).symm
  rw [sub_add_cancel, eval_eq_sum_range (p := taylor α Q), natDegree_taylor,
    Finset.sum_range_succ',
    taylor_coeff_zero, pow_zero, mul_one] at h
  rw [h, add_sub_cancel_right]

variable {v}

/-- **Lemma 9.100.3, part 1: the Taylor estimate.** Let the Taylor coefficients `Q^{[j]}(α)` with `j ≥ 1` have value at most `μ`, and let `v(a - α) ≤ 1`. Then `v(Q(a) - Q(α)) ≤ μ v(a - α)`. -/
theorem valuation_eval_sub_le {Q : K[X]} {α a : K} {μ : Γ₀}
    (hμ : ∀ j, 1 ≤ j → v ((taylor α Q).coeff j) ≤ μ) (ha : v (a - α) ≤ 1) :
    v (Q.eval a - Q.eval α) ≤ μ * v (a - α) := by
  rw [eval_sub_eval_eq_sum]
  refine v.map_sum_le fun j _ => ?_
  rw [map_mul, map_pow, pow_succ]
  calc v ((taylor α Q).coeff (j + 1)) * (v (a - α) ^ j * v (a - α))
      ≤ μ * (1 * v (a - α)) := by
        gcongr
        · exact hμ (j + 1) (Nat.le_add_left 1 j)
        · exact pow_le_one₀ zero_le ha
    _ = μ * v (a - α) := by rw [one_mul]

/-- **Lemma 9.100.3, part 1: the values are kept.** Under the bounds of `valuation_eval_sub_le`, if `μ v(a - α) < v(Q(α))`, then `v(Q(a)) = v(Q(α))`. This gives `ν(Q_i(a)) = ν(s_i)` and, for `Q = f'`, `ν(f'(a)) = η_f`. -/
theorem valuation_eval_eq {Q : K[X]} {α a : K} {μ : Γ₀}
    (hμ : ∀ j, 1 ≤ j → v ((taylor α Q).coeff j) ≤ μ) (ha : v (a - α) ≤ 1)
    (hlt : μ * v (a - α) < v (Q.eval α)) : v (Q.eval a) = v (Q.eval α) :=
  v.map_eq_of_sub_lt (lt_of_le_of_lt (valuation_eval_sub_le hμ ha) hlt)

/-- **Lemma 9.100.3, part 1: the value at a root.** Under the bounds of `valuation_eval_sub_le`, if `f(α) = 0`, then `v(f(a)) ≤ μ v(a - α)`. With the bound (A) on `a` this gives `ν(f(a)) > ν(d) + η_f`. -/
theorem valuation_eval_le_of_root {f : K[X]} {α a : K} {μ : Γ₀}
    (hμ : ∀ j, 1 ≤ j → v ((taylor α f).coeff j) ≤ μ) (ha : v (a - α) ≤ 1)
    (hroot : f.eval α = 0) : v (f.eval a) ≤ μ * v (a - α) := by
  have h := valuation_eval_sub_le hμ ha
  rwa [hroot, sub_zero] at h

end Taylor

/-! ### Lemma 9.100.5, Step 4: the least term and the claim `ν(θ) > 0` -/

section LeastTerm

variable {K : Type*} [Field K] (v : Valuation K Γ₀)

/-- **Lemma 9.100.5, Step 4: the least term.** Let `J ≠ 0` with `J(c) = 0`, and let `ℓ ≠ 0`. There is an index `j₀ ≥ 1` with `J^{[j₀]}(c) ≠ 0` such that the term `ϖ₀ = J^{[j₀]}(c) ℓ^{j₀}` has the least additive value among the terms `J^{[j]}(c) ℓ^j`. -/
theorem exists_leastTerm {J : K[X]} (hJ : J ≠ 0) {c : K} (hc : J.eval c = 0) {ℓ : K}
    (hℓ : ℓ ≠ 0) : ∃ j₀, 1 ≤ j₀ ∧ (taylor c J).coeff j₀ ≠ 0 ∧
      ∀ j, v ((taylor c J).coeff j * ℓ ^ j) ≤ v ((taylor c J).coeff j₀ * ℓ ^ j₀) := by
  obtain ⟨j₀, hj₀, hmax⟩ := (Finset.range (J.natDegree + 1)).exists_max_image
    (fun j => v ((taylor c J).coeff j * ℓ ^ j)) ⟨0, by simp⟩
  have hT : taylor c J ≠ 0 := by rwa [Ne, taylor_eq_zero]
  obtain ⟨i, hi⟩ : ∃ i, (taylor c J).coeff i ≠ 0 := by
    by_contra h
    exact hT (Polynomial.ext fun i => by simpa using not_exists.mp h i)
  have hile : i ≤ J.natDegree := by
    rw [← natDegree_taylor J c]
    exact le_natDegree_of_ne_zero hi
  have hipos : 0 < v ((taylor c J).coeff i * ℓ ^ i) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero hi (pow_ne_zero _ hℓ)
  have hj₀pos : 0 < v ((taylor c J).coeff j₀ * ℓ ^ j₀) :=
    lt_of_lt_of_le hipos (hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le hile)))
  have hj₀ne : (taylor c J).coeff j₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, map_zero] at hj₀pos
    exact lt_irrefl _ hj₀pos
  refine ⟨j₀, ?_, hj₀ne, fun j => ?_⟩
  · rcases Nat.eq_zero_or_pos j₀ with h0 | h0
    · rw [h0, taylor_coeff_zero] at hj₀ne
      exact absurd hc hj₀ne
    · exact h0
  · by_cases hj : j ≤ J.natDegree
    · exact hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), zero_mul,
        map_zero]
      exact zero_le

variable {v}

/-- **Lemma 9.100.4 and Lemma 9.100.5, Step 4: the bound by the least term.** Let each term `J^{[j]}(c) ℓ^j` have value at most `v(ϖ₀)`, and let `v(e) ≤ 1`. Then `v(J(c + ℓ e)) ≤ v(ϖ₀)`. In the chart of Proposition 4.6.13 we have `V₀ = c + ℓ e` with `v(e) = 1`, so `ν(J(V₀)) ≥ ν(ϖ₀)`. -/
theorem valuation_eval_le_leastTerm {J : K[X]} {c ℓ e ϖ : K}
    (hmax : ∀ j, v ((taylor c J).coeff j * ℓ ^ j) ≤ v ϖ) (he : v e ≤ 1) :
    v (J.eval (c + ℓ * e)) ≤ v ϖ := by
  rw [show c + ℓ * e = ℓ * e + c by ring, ← taylor_eval, eval_eq_sum_range]
  refine v.map_sum_le fun j _ => ?_
  rw [mul_pow, ← mul_assoc, map_mul, map_pow]
  calc v ((taylor c J).coeff j * ℓ ^ j) * v e ^ j ≤ v ϖ * 1 := by
        gcongr
        · exact hmax j
        · exact pow_le_one₀ zero_le he
    _ = v ϖ := mul_one _

/-- **Lemma 9.100.5, the claim of Step 4: `ν(θ) > 0`.** Let `δ` be a bound for the distance: `δ ≤ v(t - α₀)`. Let `v(t - a) < δ` and `v(d) < δ` (Step 3). Let `(a - α₀) Q(V₀) Q(c) = J(V₀)` (Step 4), `v(Q(V₀)) = v(Q(c))` (Proposition 4.6.13, step 2), `Q(c) ≠ 0` and `v(J(V₀)) ≤ v(ϖ₀)` (`valuation_eval_le_leastTerm`). Then `θ = d Q(c)² / ϖ₀` has `v(θ) < 1`. -/
theorem valuation_theta_lt_one {t a α₀ d qc qV jV ϖ : K} {δ : Γ₀} (hα : δ ≤ v (t - α₀))
    (hta : v (t - a) < δ) (hd : v d < δ) (hJ : (a - α₀) * qV * qc = jV)
    (hqV : v qV = v qc) (hqc : qc ≠ 0) (hjϖ : v jV ≤ v ϖ) : v (d * qc ^ 2 / ϖ) < 1 := by
  have h1 : v (a - α₀) = v (t - α₀) := by
    refine v.map_eq_of_sub_lt ?_
    rw [show a - α₀ - (t - α₀) = -(t - a) by ring, Valuation.map_neg]
    exact lt_of_lt_of_le hta hα
  have h2 : v d < v (a - α₀) := lt_of_lt_of_le hd (h1 ▸ hα)
  have hq : 0 < v qc ^ 2 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hqc)) 2
  have h3 : v d * v qc ^ 2 < v (a - α₀) * v qc ^ 2 := mul_lt_mul_of_pos_right h2 hq
  have h4 : v jV = v (a - α₀) * v qc ^ 2 := by
    rw [← hJ, map_mul, map_mul, hqV, pow_two, mul_assoc]
  have hϖ : 0 < v ϖ := lt_of_le_of_lt zero_le (lt_of_lt_of_le (lt_of_le_of_lt zero_le h3)
    (h4 ▸ hjϖ))
  rw [map_div₀, map_mul, map_pow, div_lt_one₀ hϖ]
  exact lt_of_lt_of_le h3 (h4 ▸ hjϖ)

end LeastTerm

/-! ### Lemma 9.100.5, Step 3: the distance -/

section Distance

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The distance is monotone** (Volume 9, proof of Corollary 9.100.15). If `E' ⊆ E`, then `dist(t, E') ≤ dist(t, E)`. So `dist(t₂, K₀) ≤ λ₂ = dist(t₂, K₀(t₁)) < ∞` for the data of T5-R. -/
theorem hasFiniteDistance_mono {V : ValuationSubring F} {E E' : IntermediateField k F} {t : F}
    (h : HasFiniteDistance V E t) (hE : E' ≤ E) : HasFiniteDistance V E' t := by
  obtain ⟨y, hy, hle⟩ := h
  exact ⟨y, hy, fun c hc => hle c (hE hc)⟩

/-- **Lemma 9.100.5, Step 3.** Let `dist(t, E) < ∞`. Let `E` be dense around `t` in a subset `S`: each ball around `t` meets `S`. Let the elements of `E` have arbitrarily small values. Then there are a bound `δ ≠ 0` with `δ ≤ v(t - α₀)` for each `α₀ ∈ E`, an element `d ∈ E` with `v(d) < δ` and `d ≠ 0`, and `a ∈ S` with `v(t - a) < v(d)`. In Step 3, `S` is the set of the quotients `P(V₀)/Q(V₀)`. -/
theorem exists_step3 {V : ValuationSubring F} {E : IntermediateField k F} {t : F}
    (h : HasFiniteDistance V E t)
    (hsmall : ∀ γ, γ ≠ 0 → ∃ d ∈ E, d ≠ 0 ∧ V.valuation d < γ) (S : Set F)
    (hdense : ∀ γ, γ ≠ 0 → ∃ a ∈ S, V.valuation (t - a) < γ) :
    ∃ δ, δ ≠ 0 ∧ (∀ α₀ ∈ E, δ ≤ V.valuation (t - α₀)) ∧ ∃ d ∈ E, d ≠ 0 ∧
      V.valuation d < δ ∧ ∃ a ∈ S, V.valuation (t - a) < V.valuation d := by
  obtain ⟨y, hy, hle⟩ := h
  have hy0 : V.valuation y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  obtain ⟨d, hdE, hd0, hd⟩ := hsmall _ hy0
  obtain ⟨a, haS, ha⟩ := hdense _ ((Valuation.ne_zero_iff _).mpr hd0)
  exact ⟨_, hy0, hle, d, hdE, hd0, hd, a, haS, ha⟩

end Distance

/-! ### Lemma 9.100.5, Step 7: the parameter `η` -/

section Step7

variable {k : Type*} [Field k]

/-- **Lemma 9.100.5, Step 7: the order of `ρ`.** Let `ψ` be nonconstant and `c₀ ∈ k`. Then `ρ(Y) = ψ(c₀ + Y) - ψ(c₀)` is `Y^e ρ₁(Y)` with `e ≥ 1` and `ρ₁(0) ≠ 0`. -/
theorem exists_pow_mul_of_natDegree_pos {ψ : k[X]} (hψ : 0 < ψ.natDegree) (c₀ : k) :
    ∃ (e : ℕ) (ρ₁ : k[X]), 1 ≤ e ∧ ρ₁.eval 0 ≠ 0 ∧ taylor c₀ ψ - C (ψ.eval c₀) = X ^ e * ρ₁ := by
  set ρ := taylor c₀ ψ - C (ψ.eval c₀) with hρdef
  have hρ : ρ ≠ 0 := by
    intro h0
    have h1 : taylor c₀ ψ = C (ψ.eval c₀) := sub_eq_zero.mp h0
    have h2 := natDegree_taylor ψ c₀
    rw [h1, natDegree_C] at h2
    omega
  have hroot : ρ.IsRoot 0 := by
    rw [IsRoot, hρdef, eval_sub, taylor_eval, zero_add, eval_C, sub_self]
  obtain ⟨q, hq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd ρ hρ 0
  rw [map_zero, sub_zero] at hq hndvd
  refine ⟨ρ.rootMultiplicity 0, q, (rootMultiplicity_pos hρ).mpr hroot, ?_, hq⟩
  rw [X_dvd_iff, coeff_zero_eq_eval_zero] at hndvd
  exact hndvd

variable {R : Type*} [CommRing R] [Algebra k R]

/-- **Lemma 9.100.5, Step 7: the identity in a `k`-algebra.** If `ψ(c₀ + Y) - ψ(c₀) = Y^e ρ₁(Y)` over `k`, then `ψ(c₀ + w) - ψ(c₀) = w^e ρ₁(w)` for each `w` in a `k`-algebra. -/
theorem aeval_shift_sub_eq {ψ ρ₁ : k[X]} {c₀ : k} {e : ℕ}
    (h : taylor c₀ ψ - C (ψ.eval c₀) = X ^ e * ρ₁) (w : R) :
    aeval (algebraMap k R c₀ + w) ψ - algebraMap k R (ψ.eval c₀) = w ^ e * aeval w ρ₁ := by
  have h1 := congrArg (aeval w) h
  rw [map_sub, map_mul, map_pow, aeval_X, aeval_C, taylor_apply, aeval_comp, map_add,
    aeval_X, aeval_C, add_comm w] at h1
  exact h1

/-- **Lemma 9.100.5, Step 7: `ρ₁(w)` is a unit.** In a local `k`-algebra, if `ρ₁(0) ≠ 0` and `w` lies in the maximal ideal, then `ρ₁(w)` is a unit. -/
theorem isUnit_aeval_of_mem [IsLocalRing R] {ρ₁ : k[X]} (hρ : ρ₁.eval 0 ≠ 0) {w : R}
    (hw : w ∈ maximalIdeal R) : IsUnit (aeval w ρ₁) := by
  have hdvd := sub_dvd_eval_sub w 0 (ρ₁.map (algebraMap k R))
  rw [sub_zero, eval_zero_map, eval_map_algebraMap] at hdvd
  obtain ⟨r, hr⟩ := hdvd
  have hu : IsUnit (algebraMap k R (ρ₁.eval 0)) := (isUnit_iff_ne_zero.mpr hρ).map _
  by_contra hne
  have hm : aeval w ρ₁ ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hne
  have hwr : w * r ∈ maximalIdeal R := Ideal.mul_mem_right r _ hw
  have : algebraMap k R (ρ₁.eval 0) ∈ maximalIdeal R := by
    have h2 : algebraMap k R (ρ₁.eval 0) = aeval w ρ₁ - w * r := by rw [← hr]; ring
    rw [h2]
    exact Ideal.sub_mem _ hm hwr
  exact (mem_maximalIdeal _).mp this hu

/-- **Lemma 9.100.5, Step 7: the congruence for `η₀`.** If `ε ≡ 1`, `θ ≡ 0` and `S ≡ s` modulo an ideal `I`, then `ε S + θ z ≡ s` modulo `I`. Here `η₀ = ε_Q⁻¹ Σ ζ_j (c₀ + w)^j + θ Z₁`. -/
theorem sub_mem_of_congr {I : Ideal R} {ε θ S s : R} (z : R) (hε : ε - 1 ∈ I) (hθ : θ ∈ I)
    (hS : S - s ∈ I) : ε * S + θ * z - s ∈ I := by
  have h : ε * S + θ * z - s = (ε - 1) * S + (S - s) + θ * z := by ring
  rw [h]
  exact I.add_mem (I.add_mem (I.mul_mem_right S hε) hS) (I.mul_mem_right z hθ)

/-- **Lemma 9.100.5, Step 7: the residues of the `ζ_j`.** If `ζ_j ≡ ζ̄_j` modulo `I` for each `j`, then `Σ_j ζ_j y^j ≡ ψ(y)` modulo `I`, with `ψ = Σ_j ζ̄_j Y^j`. -/
theorem sum_sub_aeval_mem {I : Ideal R} (s : Finset ℕ) (ζ : ℕ → R) (ζbar : ℕ → k) (y : R)
    (hζ : ∀ j ∈ s, ζ j - algebraMap k R (ζbar j) ∈ I) :
    ∑ j ∈ s, ζ j * y ^ j - aeval y (∑ j ∈ s, C (ζbar j) * X ^ j) ∈ I := by
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [← Finset.sum_sub_distrib]
  refine I.sum_mem fun j hj => ?_
  rw [← sub_mul]
  exact I.mul_mem_right _ (hζ j hj)

/-- **Lemma 9.100.5, Step 7: a system of parameters.** Let `R` be local, let `(w, u)` generate the maximal ideal, and let `η ≡ w^e υ` modulo `(u)` with `υ` a unit. Then the maximal ideal lies in the radical of `(η, u)`. So `(u, η)` is a system of parameters. -/
theorem le_radical_of_sub_mem [IsLocalRing R] {u : Set R} {w η υ : R} {e : ℕ}
    (hm : Ideal.span (insert w u) = maximalIdeal R) (hυ : IsUnit υ)
    (hη : η - w ^ e * υ ∈ Ideal.span u) :
    maximalIdeal R ≤ (Ideal.span (insert η u)).radical := by
  set J := Ideal.span (insert η u)
  have huJ : Ideal.span u ≤ J := Ideal.span_mono (Set.subset_insert _ _)
  have hηJ : η ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hwe : w ^ e ∈ J := by
    obtain ⟨υ', hυ'⟩ := hυ.exists_right_inv
    have h1 : w ^ e = (η - (η - w ^ e * υ)) * υ' := by
      rw [sub_sub_cancel, mul_assoc, hυ', mul_one]
    rw [h1]
    exact J.mul_mem_right _ (J.sub_mem hηJ (huJ hη))
  rw [← hm, Ideal.span_le]
  rintro x (rfl | hx)
  · exact ⟨e, hwe⟩
  · exact Ideal.le_radical (huJ (Ideal.subset_span hx))

/-- **Lemma 9.100.5, Step 7.** Let `R` be a local `k`-algebra, let `(w, u)` generate the maximal ideal, let `ψ` over `k` be nonconstant (Step 6), `c₀ ∈ k`, and `η₀ ≡ ψ(c₀ + w)` modulo `(u)`. Put `η = η₀ - ψ(c₀)`. Then `η` lies in the maximal ideal, and the maximal ideal lies in the radical of `(η, u)`. So `(u, η)` is a system of parameters. -/
theorem step7_le_radical [IsLocalRing R] {u : Set R} {w η₀ : R}
    (hm : Ideal.span (insert w u) = maximalIdeal R) {ψ : k[X]} (hψ : 0 < ψ.natDegree) (c₀ : k)
    (hη₀ : η₀ - aeval (algebraMap k R c₀ + w) ψ ∈ Ideal.span u) :
    η₀ - algebraMap k R (ψ.eval c₀) ∈ maximalIdeal R ∧
      maximalIdeal R ≤ (Ideal.span (insert (η₀ - algebraMap k R (ψ.eval c₀)) u)).radical := by
  obtain ⟨e, ρ₁, he, hρ, hfac⟩ := exists_pow_mul_of_natDegree_pos hψ c₀
  have hw : w ∈ maximalIdeal R := hm ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hu : Ideal.span u ≤ maximalIdeal R := hm ▸ Ideal.span_mono (Set.subset_insert _ _)
  have hid := aeval_shift_sub_eq hfac w
  have hsub : η₀ - algebraMap k R (ψ.eval c₀) - w ^ e * aeval w ρ₁ ∈ Ideal.span u := by
    rw [← hid]
    convert hη₀ using 1
    ring
  refine ⟨?_, le_radical_of_sub_mem hm (isUnit_aeval_of_mem hρ hw) hsub⟩
  have hwe : w ^ e * aeval w ρ₁ ∈ maximalIdeal R :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hw e (by omega))
  have h2 : η₀ - algebraMap k R (ψ.eval c₀) =
      (η₀ - algebraMap k R (ψ.eval c₀) - w ^ e * aeval w ρ₁) + w ^ e * aeval w ρ₁ := by ring
  rw [h2]
  exact Ideal.add_mem _ (hu hsub) hwe

end Step7

end T5LemmaQF

end Singularity
