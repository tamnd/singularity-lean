/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SwapLemma

/-!
# An Artin-Schreier defect when `0 ∈ R` (Section 9.57)

This file is part of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678). It formalizes parts of Volume 9, Section 9.57, of the handbook (the generic removal lemma): Theorem 9.57.7, parts 1 to 3 (an Artin-Schreier defect when `0 ∈ R`), the reduction of Corollary 9.57.5, part 1 (algebraic maximality for generic coefficients), and Corollary 9.57.6.

Parts 2 and 3 of Theorem 9.57.7 are proved in the valued field setting of `Singularity.T5SwapLemma`. Let `k ⊆ Ω` be fields of characteristic `p`, with `Ω` algebraically closed, and let `W` be a valuation subring of `Ω`. The valuations are multiplicative, so the additive statement `ν(x) < 0` is `1 < v(x)`. The field `K` is `K_Δ`, the element `A` is the series `∑ₖ u^{-e_k}`, `Y = φ(A) = A ^ p - A`, the field `B = K(Y)` is `B_Δ`, and the field `L` is `L_Δ`.

## The proof

1. **Part 1.** If `e_k > p e_{k+1}` and `e_k > 0`, then `p e_{k+1} < e_k < p e_k`. So the exponents of `Y` interleave, `p e_k ≠ e_j` for all `k` and `j`, and `e_k` tends to `0` (`exponents`).
2. **Step (a), the automorphism.** Assume that for each `a` algebraic over `K` there is `c ∈ K` with `1 < v(A - c) < v(A - a)`. This is the transcendental type of the partial sums of `A` (Lemma 9.33.6, part 1, with Lemma 9.6.1), whose values `ν(A - A_{≤M}) = -e_{M+1}` are negative. Then `v(f(A + 1)) = v(f(A))` for each `f ∈ Polynomial K`: take `c ∈ K` nearer to `A` than each root of `f`. Then `c` is also nearer to `A + 1` than each root, and `v(f(A)) = v(f(c)) = v(f(A + 1))` (`valuation_aeval_add_eq`). Since `φ(A + 1) = φ(A)`, each `c ∈ B` has `v(A + 1 - c) = v(A - c)` (`valuation_add_one_sub_eq`). The file does not construct the automorphism `A ↦ A + 1`: it writes `c = r(Y) / s(Y)` and uses the polynomials `r ∘ φ` and `s ∘ φ`.
3. **Step (b).** For `c ∈ B`, `v(A - c) < 1` would give `v(1) < 1`. If `v(A - c) = 1`, the residue `r ∈ K` of `A - c` gives `c + r ∈ B` with `v(A - c - r) < 1`. So `1 < v(A - c)` (`one_lt_valuation_sub_of_mem_baseField`).
4. **Step (c).** Each `d ∈ L` is a limit of elements of `B` (Lemma 3.57.1), so `1 < v(A - d)` (`one_lt_valuation_sub`).
5. **Part 3.** If `φ(a) = Y` with `a ∈ L`, then `x = A - a` has `x ^ p = x` and `1 < v(x)`, which is false. So `X ^ p - X - Y` has no root in `L`, and `Y ∉ φ(L)` (`pow_sub_self_ne`).

## Main results

* `exponents`: Theorem 9.57.7, part 1, the exponents.
* `valuation_aeval_add_eq` and `valuation_add_one_sub_eq`: Theorem 9.57.7, part 2, Step (a).
* `one_lt_valuation_sub_of_mem_baseField` and `one_lt_valuation_sub`: Theorem 9.57.7, part 2: `ν(A - d) < 0` for each `d ∈ L_Δ`.
* `artinSchreierDefect`: Theorem 9.57.7, parts 2 and 3: `A ∉ L_Δ`, and `X ^ p - X - Y` has no root in `L_Δ`.
* `algMax_iff_of_generic`: the reduction of Corollary 9.57.5, part 1.
* `transcendental_pow_of_not_mem`: the reduction of Corollary 9.57.6.

## The hypotheses

* `hA` in part 2 is the transcendental type of the partial sums of `A` over `K_Δ` with negative values. It comes from Lemma 9.33.6, part 1, for `A` and Lemma 9.6.1. These are not linked to the Hahn series of `Singularity.T5RegimeANonempty` in this file.
* `hres` says that each element of `K_Δ(A)` of value `1` has a residue in `K_Δ`. This holds since `K_Δ(A) ⊆ H_Δ` and the residue field of `H_Δ` is `k ⊆ K_Δ`.
* `hL` says that each element of `L_Δ` is a limit of elements of `B_Δ` (Lemma 3.57.1).
* In `algMax_iff_of_generic`, the inputs are the named statements of Proposition 9.33.30, of Corollary 9.41.5, part 1, with Theorem 9.41.13 and Proposition 9.57.4, of Theorem 9.57.2, and of Proposition 9.41.14, part 2. Theorem 9.57.2 (the generic removal lemma) and Proposition 9.41.14 are not in Lean.

## What is not proved

* Theorem 9.57.7, part 3, the degree `[L_Δ(A) : L_Δ] = p` and the immediacy, and parts 4 and 5, are not formalized. Mathlib has no irreducibility criterion for Artin-Schreier polynomials and no immediate extensions.
* The distance `dist(A, L_Δ) = 0` is not stated. Only the strict bound `ν(A - d) < 0` is proved.
* Theorem 9.57.2, Propositions 9.57.3 and 9.57.4, and Corollary 9.57.5, parts 2 and 3, are not formalized.
* Target T5 is not proved here.

## References

* The handbook, Volume 9, Section 9.57 (Theorem 9.57.2, Corollary 9.57.5, Corollary 9.57.6 and Theorem 9.57.7), Section 9.33 (Lemma 9.33.6 and Proposition 9.33.30), Section 9.41 (Corollary 9.41.5, Theorem 9.41.13 and Proposition 9.41.14), Lemma 9.6.1, and Volume 3, Lemma 3.57.1.
* The plan of Target T5 (issue #678).
-/

open Polynomial IntermediateField Filter Topology

namespace Singularity

namespace T5ArtinSchreierDefect

open T5ExchangeStep T5SwapLemma

/-! ### Part 1: the exponents -/

/-- **Theorem 9.57.7, part 1.** Let `p ≥ 2`, and let `e_k > 0` with `e_k > p e_{k+1}` for every `k`. Then the sequence `e` decreases strictly and tends to `0`, the exponents of `Y` interleave as `p e_{k+1} < e_k < p e_k`, and `p e_k ≠ e_j` for all `k` and `j`. So no two terms of `Y = ∑ₖ u^{-p e_k} - ∑ₖ u^{-e_k}` cancel. -/
theorem exponents {p : ℕ} (hp : 2 ≤ p) {e : ℕ → ℝ} (hpos : ∀ k, 0 < e k)
    (hrec : ∀ k, (p : ℝ) * e (k + 1) < e k) :
    StrictAnti e ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ k, (p : ℝ) * e (k + 1) < e k ∧ e k < p * e k) ∧ ∀ k j, (p : ℝ) * e k ≠ e j := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlt : ∀ k, e k < p * e k := fun k => by nlinarith [hpos k]
  have hanti : StrictAnti e :=
    strictAnti_nat_of_succ_lt fun k => (hlt (k + 1)).trans (hrec k)
  refine ⟨hanti, ?_, fun k => ⟨hrec k, hlt k⟩, fun k j heq => ?_⟩
  · have hbound : ∀ k, e k ≤ e 0 * (1 / 2) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 : (2 : ℝ) * e (k + 1) ≤ p * e (k + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hpos _).le
        have := hrec k
        rw [pow_succ, ← mul_assoc]
        linarith
    have hlim : Tendsto (fun k : ℕ => e 0 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (e 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => (hpos k).le) hbound
  · rcases lt_or_ge j k with hjk | hkj
    · have h1 : e k ≤ e (j + 1) := hanti.antitone hjk
      have h2 : (p : ℝ) * e k ≤ p * e (j + 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [hrec j]
    · have h1 : e j ≤ e k := hanti.antitone hkj
      linarith [hlt k]

/-! ### Part 2: the automorphism `A ↦ A + 1` -/

section Defect

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {K : IntermediateField k Ω} {A : Ω}

/-- **The value of a polynomial at a second limit.** Let `Ω` be algebraically closed. Assume that for each `a` algebraic over `K` there is `c ∈ K` with `v(u) < v(A - c) < v(A - a)`. Then `v(f(A + u)) = v(f(A))` for each `f ∈ Polynomial K`. This is Lemma 3.58.3, part 3, for the two limits `A` and `A + u`. -/
theorem valuation_aeval_add_eq [IsAlgClosed Ω] {u : Ω}
    (hA : ∀ a : Ω, IsAlgebraic K a →
      ∃ c ∈ K, W.valuation u < W.valuation (A - c) ∧ W.valuation (A - c) < W.valuation (A - a))
    (f : Polynomial K) : W.valuation (aeval (A + u) f) = W.valuation (aeval A f) := by
  by_cases hf : f = 0
  · simp [hf]
  set P : Polynomial Ω := f.map (algebraMap K Ω) with hP
  have hev : ∀ x, P.eval x = aeval x f := fun x => eval_map_algebraMap f x
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero hf
  have hroots : ∀ β ∈ P.roots, ∃ d ∈ K, W.valuation (A - d) < W.valuation (A - β) := by
    intro β hβ
    obtain ⟨c, hc, -, hlt⟩ := hA β ⟨f, hf, by rw [← hev]; exact (mem_roots hP0).1 hβ⟩
    exact ⟨c, hc, hlt⟩
  obtain ⟨d, hd, hdlt⟩ := T5ExactDistance.exists_forall_valuation_sub_lt P.roots hroots
  obtain ⟨c, hc, hu, hcd⟩ := hA d (isAlgebraic_of_mem hd)
  have hcβ : ∀ β ∈ P.roots, W.valuation (A - c) < W.valuation (A - β) :=
    fun β hβ => hcd.trans (hdlt β hβ)
  have hshift : ∀ x, W.valuation (A - c) ≤ W.valuation (A - x) →
      W.valuation (A + u - x) = W.valuation (A - x) := by
    intro x hx
    rw [show A + u - x = (A - x) + u by ring]
    exact Valuation.map_add_eq_of_lt_left _ (hu.trans_le hx)
  have h1 := valuation_eval_eq (W := W) P hcβ
  have h2 : ∀ β ∈ P.roots, W.valuation (A + u - c) < W.valuation (A + u - β) := by
    intro β hβ
    rw [hshift c le_rfl, hshift β (hcβ β hβ).le]
    exact hcβ β hβ
  rw [← hev, ← hev, ← valuation_eval_eq (W := W) P h2, h1]

/-- `φ(A + 1) = φ(A)` in characteristic `p`. -/
theorem add_one_pow_sub {p : ℕ} [Fact p.Prime] [CharP Ω p] (A : Ω) :
    (A + 1) ^ p - (A + 1) = A ^ p - A := by
  rw [add_pow_char, one_pow]
  ring

/-- **Theorem 9.57.7, part 2, Step (a).** In characteristic `p`, let `Ω` be algebraically closed, and assume that for each `a` algebraic over `K` there is `c ∈ K` with `1 < v(A - c) < v(A - a)`. Then each `c ∈ B = K(φ(A))` has `v(A + 1 - c) = v(A - c)`. In the handbook this is the statement that the automorphism `A ↦ A + 1` preserves `ν` and fixes `B`. -/
theorem valuation_add_one_sub_eq {p : ℕ} [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (hA : ∀ a : Ω, IsAlgebraic K a →
      ∃ c ∈ K, 1 < W.valuation (A - c) ∧ W.valuation (A - c) < W.valuation (A - a))
    {c : Ω} (hc : c ∈ genField K (A ^ p - A)) :
    W.valuation (A + 1 - c) = W.valuation (A - c) := by
  have hA' : ∀ a : Ω, IsAlgebraic K a → ∃ c ∈ K,
      W.valuation 1 < W.valuation (A - c) ∧ W.valuation (A - c) < W.valuation (A - a) := by
    intro a ha
    obtain ⟨c, hc, h1, h2⟩ := hA a ha
    exact ⟨c, hc, by rwa [map_one], h2⟩
  have hval := valuation_aeval_add_eq hA'
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff _ _).1 ((IntermediateField.mem_restrictScalars k).1 hc)
  set φ : Polynomial K := X ^ p - X
  have hφ : ∀ x : Ω, x ^ p - x = A ^ p - A → ∀ q : Polynomial K, aeval (A ^ p - A) q = aeval x (q.comp φ) := by
    intro x hx q
    rw [aeval_comp]
    simp only [φ, map_sub, map_pow, aeval_X]
    rw [hx]
  have hA1 : (A + 1) ^ p - (A + 1) = A ^ p - A := add_one_pow_sub A
  set R := r.comp φ
  set S := s.comp φ
  have hcA : c = aeval A R / aeval A S := by rw [hrs, hφ A rfl r, hφ A rfl s]
  have hcA1 : c = aeval (A + 1) R / aeval (A + 1) S := by rw [hrs, hφ _ hA1 r, hφ _ hA1 s]
  have hS : W.valuation (aeval (A + 1) S) = W.valuation (aeval A S) := hval S
  by_cases hS0 : aeval A S = 0
  · have hc0 : c = 0 := by rw [hcA, hS0, div_zero]
    obtain ⟨c₀, -, h1, h2⟩ := hA 0 isAlgebraic_zero
    rw [sub_zero] at h2
    rw [hc0, sub_zero, sub_zero]
    exact Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h1.trans h2)
  · have hS1 : aeval (A + 1) S ≠ 0 := by
      intro h0
      rw [h0, map_zero, eq_comm, map_eq_zero] at hS
      exact hS0 hS
    have key : ∀ x : Ω, aeval x S ≠ 0 → x - aeval x R / aeval x S = aeval x (X * S - R) / aeval x S := by
      intro x hx
      rw [eq_div_iff hx, sub_mul, div_mul_cancel₀ _ hx]
      simp only [map_sub, map_mul, aeval_X]
    rw [hcA1, key _ hS1, ← hcA1, hcA, key _ hS0, map_div₀, map_div₀, hval, hS]

/-- `B = K(φ(A)) ≤ K(A)`. -/
theorem baseField_le {p : ℕ} : genField K (A ^ p - A) ≤ genField K A :=
  genField_le (le_genField K A) (sub_mem (pow_mem (mem_genField_self K A) p) (mem_genField_self K A))

/-- **Theorem 9.57.7, part 2, Step (b).** Under the hypotheses of `valuation_add_one_sub_eq`, assume also that each element of `K(A)` of value `1` has a residue in `K`. Then each `c ∈ B = K(φ(A))` has `1 < v(A - c)`, that is, `ν(A - c) < 0`. -/
theorem one_lt_valuation_sub_of_mem_baseField {p : ℕ} [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (hA : ∀ a : Ω, IsAlgebraic K a →
      ∃ c ∈ K, 1 < W.valuation (A - c) ∧ W.valuation (A - c) < W.valuation (A - a))
    (hres : ∀ x ∈ genField K A, W.valuation x = 1 → ∃ r ∈ K, W.valuation (x - r) < 1)
    {c : Ω} (hc : c ∈ genField K (A ^ p - A)) : 1 < W.valuation (A - c) := by
  have hsmall : ∀ c ∈ genField K (A ^ p - A), ¬ W.valuation (A - c) < 1 := by
    intro c hc hlt
    have hinv := valuation_add_one_sub_eq hA hc
    have h1 : (1 : Ω) = (A + 1 - c) - (A - c) := by ring
    have := Valuation.map_sub W.valuation (A + 1 - c) (A - c)
    rw [← h1, map_one, hinv, max_self] at this
    exact not_lt.2 this hlt
  refine lt_of_not_ge fun hle => ?_
  rcases hle.lt_or_eq with hlt | heq
  · exact hsmall c hc hlt
  · have hmem : A - c ∈ genField K A := sub_mem (mem_genField_self K A) (baseField_le hc)
    obtain ⟨r, hr, hlt⟩ := hres (A - c) hmem heq
    refine hsmall (c + r) (add_mem hc (le_genField K _ hr)) ?_
    rw [show A - (c + r) = A - c - r by ring]
    exact hlt

/-- **Theorem 9.57.7, part 2.** Under the hypotheses of `one_lt_valuation_sub_of_mem_baseField`, let each element of `L` be a limit of elements of `B = K(φ(A))`. Then each `d ∈ L` has `1 < v(A - d)`, that is, `ν(A - d) < 0`. -/
theorem one_lt_valuation_sub {p : ℕ} [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (hA : ∀ a : Ω, IsAlgebraic K a →
      ∃ c ∈ K, 1 < W.valuation (A - c) ∧ W.valuation (A - c) < W.valuation (A - a))
    (hres : ∀ x ∈ genField K A, W.valuation x = 1 → ∃ r ∈ K, W.valuation (x - r) < 1)
    {L : IntermediateField k Ω} (hL : ∀ d ∈ L, IsValuationLimit (genField K (A ^ p - A)) W d)
    {d : Ω} (hd : d ∈ L) : 1 < W.valuation (A - d) := by
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨c, hc⟩ := hL d hd 1 one_ne_zero
  rw [map_one] at hc
  have hB := one_lt_valuation_sub_of_mem_baseField hA hres c.2
  have : A - (c : Ω) = (A - d) + (d - algebraMap (genField K (A ^ p - A)) Ω c) := by
    change A - (c : Ω) = (A - d) + (d - (c : Ω))
    ring
  have hle' := Valuation.map_add W.valuation (A - d) (d - algebraMap (genField K (A ^ p - A)) Ω c)
  rw [← this] at hle'
  exact not_lt.2 (hle'.trans (max_le hle hc.le)) hB

/-- If `x ^ p = x` with `p ≥ 2`, then `v(x) ≤ 1`. -/
theorem valuation_le_one_of_pow_eq_self {p : ℕ} (hp : 2 ≤ p) {x : Ω} (hx : x ^ p = x) :
    W.valuation x ≤ 1 := by
  refine le_of_not_gt fun h1 => ?_
  have hpow : 1 < W.valuation x ^ (p - 1) := one_lt_pow' h1 (by omega)
  have := mul_lt_mul_of_pos_left hpow (zero_lt_one.trans h1)
  rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), ← map_pow, hx] at this
  exact lt_irrefl _ this

/-- **Theorem 9.57.7, parts 2 and 3** (an Artin-Schreier defect when `0 ∈ R`). In characteristic `p`, let `Ω` be algebraically closed, and assume the following.
* For each `a` algebraic over `K = K_Δ` there is `c ∈ K` with `1 < v(A - c) < v(A - a)`.
* Each element of `K(A)` of value `1` has a residue in `K`.
* Each element of `L = L_Δ` is a limit of elements of `B = K(Y)`, with `Y = φ(A) = A ^ p - A`.
Then `1 < v(A - d)` for each `d ∈ L`, so `A ∉ L`, and `X ^ p - X - Y` has no root in `L`, so `Y ∉ φ(L)`. -/
theorem artinSchreierDefect {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (hA : ∀ a : Ω, IsAlgebraic K a →
      ∃ c ∈ K, 1 < W.valuation (A - c) ∧ W.valuation (A - c) < W.valuation (A - a))
    (hres : ∀ x ∈ genField K A, W.valuation x = 1 → ∃ r ∈ K, W.valuation (x - r) < 1)
    {L : IntermediateField k Ω} (hL : ∀ d ∈ L, IsValuationLimit (genField K (A ^ p - A)) W d) :
    (∀ d ∈ L, 1 < W.valuation (A - d)) ∧ A ∉ L ∧ ∀ a ∈ L, a ^ p - a ≠ A ^ p - A := by
  have h2 : ∀ d ∈ L, 1 < W.valuation (A - d) := fun d hd => one_lt_valuation_sub hA hres hL hd
  refine ⟨h2, fun hAL => ?_, fun a ha heq => ?_⟩
  · have := h2 A hAL
    rw [sub_self, map_zero] at this
    exact not_lt_zero this
  · have hx : (A - a) ^ p = A - a := by
      rw [sub_pow_char]
      linear_combination -heq
    exact not_le.2 (h2 a ha) (valuation_le_one_of_pow_eq_self hp.out.two_le hx)

/-- **The reduction of Corollary 9.57.6.** In characteristic `p`, let `L` be relatively algebraically closed in a set `H`, let `W₀ ∈ H` and `W₀ ∉ L`. Then `Y₀ = W₀ ^ p` is transcendental over `L`. In the handbook, `L` is relatively algebraically closed in `H` by Corollary 9.57.5, part 1, and `W₀ ∉ L` by Proposition 9.57.4. -/
theorem transcendental_pow_of_not_mem {p : ℕ} [hp : Fact p.Prime] {L : IntermediateField k Ω}
    {H : Set Ω} (hclosed : ∀ x ∈ H, IsAlgebraic L x → x ∈ L) {W₀ : Ω} (hW₀ : W₀ ∈ H)
    (hW₀L : W₀ ∉ L) : Transcendental L (W₀ ^ p) := by
  intro halg
  have hQ : (X ^ p : Polynomial L).natDegree ≠ 0 := by
    rw [natDegree_X_pow]
    exact hp.out.ne_zero
  have h : IsAlgebraic L (aeval W₀ (X ^ p : Polynomial L)) := by
    simp only [map_pow, aeval_X]
    exact halg
  exact hW₀L (hclosed W₀ hW₀ (isAlgebraic_of_isAlgebraic_aeval le_rfl _ hQ h))

end Defect

/-! ### The reduction of Corollary 9.57.5, part 1 -/

/-- **The reduction of Corollary 9.57.5, part 1.** Assume (GEN), and let `r = |R| ≥ 1` be the number of recurring classes. The inputs are the following statements.
* `hOne`: if `|R| = 1`, then `L` is not algebraically maximal (Proposition 9.33.30).
* `hInsep`: if `|R| ≥ 2`, then no `L_Δ` has a proper immediate purely inseparable extension (Corollary 9.41.5, part 1, Theorem 9.41.13, and Proposition 9.57.4).
* `hRemoval`: the removal lemma holds at every admissible `Δ` (Theorem 9.57.2).
* `hMax`: the two statements above give the algebraic maximality of `L` (Proposition 9.41.14, parts 2 and 3).
Then `L` is algebraically maximal if and only if `|R| ≥ 2`. -/
theorem algMax_iff_of_generic {AlgMax NoImmediateInsep Removal : Prop} {r : ℕ} (hr : 1 ≤ r)
    (hOne : r = 1 → ¬ AlgMax) (hInsep : 2 ≤ r → NoImmediateInsep) (hRemoval : Removal)
    (hMax : NoImmediateInsep → Removal → AlgMax) : AlgMax ↔ 2 ≤ r := by
  constructor
  · intro h
    by_contra h2
    exact hOne (by omega) h
  · intro h2
    exact hMax (hInsep h2) hRemoval

end T5ArtinSchreierDefect

end Singularity
