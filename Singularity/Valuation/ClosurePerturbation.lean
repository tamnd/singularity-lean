/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Perturb

/-!
# A near element has the same closure, in an algebraically closed field

This file is a step to Target T5 of the milestone S13 (issue #678). It proves Lemma 9.10.2 of the handbook (Volume 9, Section 9.10) in the closure form inside an algebraically closed field `Ω`. It does not use the completion.

Let `Ω` be an algebraically closed field with a valuation subring `W`, and let `w` be the valuation of `W`. We use multiplicative notation: a smaller value means that two elements are nearer. Let `K` be a field with an algebra map to `Ω`, and let `η ∈ Ω` have a finite distance from the algebraic closure of `K`: there is `y ≠ 0` with `w(y) ≤ w(η - a)` for each `a ∈ Ω` that is algebraic over `K`. Let `η' ∈ Ω` with `w(η' - η) < w(y)`. Let the value group of `w` be archimedean. Let `M ⊆ Ω` be a set that is closed under the subtraction of elements of `K(η')`, and let each element of `M` be a limit of elements of `K(η)`. Then each element of `M` is a limit of elements of `K(η')`.

## The proof

Put `δ = w((η' - η) / y) < 1`. The isomorphism `φ : K(η) → K(η')` with `φ(η) = η'` has `w(φ c - c) ≤ δ w(c)` (`Singularity.T5Perturb.valuation_perturbationEquiv_sub_le`, Lemma P3 of Section 9.4).

1. **One step** (`exists_valuation_sub_le_of_limit`). Let `a ∈ M`, `a ≠ 0`. Take `c ∈ K(η)` with `w(a - c) < δ w(a)`. Then `w(c) = w(a)`, and `d = φ c ∈ K(η')` has `w(a - d) ≤ δ w(a)`.
2. **The iteration** (`exists_valuation_sub_le_pow_mul`). The element `a - d` is in `M`, so step 1 applies to it. After `n` steps, `w(a - d) ≤ δ ^ n w(a)` for some `d ∈ K(η')`.
3. **The limit** (`limit_of_near`). The value group is archimedean, so `δ ^ n w(a) < w(y')` for some `n`.

The element `η'` has the same bound `y` for the distance from the algebraic closure of `K` (`le_valuation_sub_of_near`).

## Main results

* `Singularity.ClosurePerturbation.limit_of_near`: the closure form of Lemma 9.10.2 for a field `K`.
* `Singularity.ClosurePerturbation.limit_adjoin_insert_of_near`: the same statement for `K = k(S)`, with the fields `k(S, η)` and `k(S, η')`, and for an intermediate field `M` that contains `S` and `η'`.

## References

* Volume 9, Section 9.10 of the handbook (Lemma 9.10.2) and Section 9.4 (Lemma P3).
-/

open IntermediateField Polynomial

namespace Singularity

namespace ClosurePerturbation

open T5Perturb

section Field

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)
  {η η' y : Ω}

/-- **One step of the approximation.** Let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, let `w(η' - η) < w(y)` and `η' ≠ η`. Let `a` be a limit of elements of `K(η)`. Then there is `d ∈ K(η')` with `w(a - d) ≤ δ w(a)`, where `δ = w((η' - η) / y)`. -/
theorem exists_valuation_sub_le_of_limit
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) (hne : η' ≠ η) {a : Ω}
    (ha : ∀ y' : Ω, y' ≠ 0 → ∃ c ∈ K⟮η⟯, W.valuation (a - c) < W.valuation y') :
    ∃ d ∈ K⟮η'⟯, W.valuation (a - d) ≤ W.valuation ((η' - η) / y) * W.valuation a := by
  by_cases ha0 : a = 0
  · exact ⟨0, zero_mem _, by simp [ha0]⟩
  have hy : y ≠ 0 := ne_zero_of_valuation_sub_lt W hz
  have hδ : W.valuation ((η' - η) / y) < 1 := valuation_div_lt_one W hz
  have hy' : (η' - η) / y * a ≠ 0 := mul_ne_zero (div_ne_zero (sub_ne_zero.2 hne) hy) ha0
  obtain ⟨c, hc, hac⟩ := ha _ hy'
  rw [map_mul] at hac
  have hηt : Transcendental K η := transcendental_of_valuation_le W hy hdist
  have hηt' : Transcendental K η' := transcendental_of_valuation_sub_lt W hdist hz
  have hca : W.valuation (c - a) < W.valuation a := by
    rw [Valuation.map_sub_swap]
    exact hac.trans_le (mul_le_of_le_one_left' hδ.le)
  have hwc : W.valuation c = W.valuation a := Valuation.map_eq_of_sub_lt _ hca
  set x : K⟮η⟯ := ⟨c, hc⟩
  have hφ := valuation_perturbationEquiv_sub_le W hdist hz hηt hηt' x
  refine ⟨perturbationEquiv K hηt hηt' x, (perturbationEquiv K hηt hηt' x).2, ?_⟩
  have e : a - (perturbationEquiv K hηt hηt' x : Ω) =
      (a - c) - ((perturbationEquiv K hηt hηt' x : Ω) - x) := by
    simp [x]
  rw [e]
  refine Valuation.map_sub_le _ hac.le ?_
  simpa [x, hwc] using hφ

/-- **The iteration.** Under the hypotheses of `exists_valuation_sub_le_of_limit`, let `M` be closed under the subtraction of elements of `K(η')`, and let each element of `M` be a limit of elements of `K(η)`. Then for each `a ∈ M` and each `n` there is `d ∈ K(η')` with `w(a - d) ≤ δ ^ n w(a)`. -/
theorem exists_valuation_sub_le_pow_mul
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) (hne : η' ≠ η) {M : Set Ω}
    (hM : ∀ a ∈ M, ∀ d ∈ K⟮η'⟯, a - d ∈ M)
    (hlim : ∀ a ∈ M, ∀ y' : Ω, y' ≠ 0 → ∃ c ∈ K⟮η⟯, W.valuation (a - c) < W.valuation y')
    (n : ℕ) : ∀ a ∈ M, ∃ d ∈ K⟮η'⟯,
      W.valuation (a - d) ≤ W.valuation ((η' - η) / y) ^ n * W.valuation a := by
  induction n with
  | zero => exact fun a _ => ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    intro a ha
    obtain ⟨d, hd, had⟩ := ih a ha
    obtain ⟨d₁, hd₁, h₁⟩ :=
      exists_valuation_sub_le_of_limit W hdist hz hne (hlim _ (hM a ha d hd))
    refine ⟨d + d₁, add_mem hd hd₁, ?_⟩
    rw [← sub_sub]
    calc W.valuation (a - d - d₁) ≤ W.valuation ((η' - η) / y) * W.valuation (a - d) := h₁
      _ ≤ W.valuation ((η' - η) / y) *
          (W.valuation ((η' - η) / y) ^ n * W.valuation a) := mul_le_mul' le_rfl had
      _ = W.valuation ((η' - η) / y) ^ (n + 1) * W.valuation a := by
        rw [pow_succ', mul_assoc]

/-- **A near element has the same closure** (Lemma 9.10.2 of the handbook, in the closure form). Let the value group of `w` be archimedean. Let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, and let `w(η' - η) < w(y)`. Let `M` be closed under the subtraction of elements of `K(η')`, and let each element of `M` be a limit of elements of `K(η)`. Then each element of `M` is a limit of elements of `K(η')`. -/
theorem limit_of_near
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) {M : Set Ω}
    (hM : ∀ a ∈ M, ∀ d ∈ K⟮η'⟯, a - d ∈ M)
    (hlim : ∀ a ∈ M, ∀ y' : Ω, y' ≠ 0 → ∃ c ∈ K⟮η⟯, W.valuation (a - c) < W.valuation y') :
    ∀ a ∈ M, ∀ y' : Ω, y' ≠ 0 → ∃ c ∈ K⟮η'⟯, W.valuation (a - c) < W.valuation y' := by
  by_cases hne : η' = η
  · subst hne
    exact hlim
  intro a ha y' hy'
  by_cases ha0 : a = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [ha0, sub_zero, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy')
  obtain ⟨n, hn⟩ := harch _ (y' / a) (valuation_div_lt_one W hz) (div_ne_zero hy' ha0)
  obtain ⟨d, hd, had⟩ := exists_valuation_sub_le_pow_mul W hdist hz hne hM hlim n a ha
  refine ⟨d, hd, had.trans_lt ?_⟩
  have hwa : W.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  calc W.valuation ((η' - η) / y) ^ n * W.valuation a < W.valuation (y' / a) * W.valuation a :=
        mul_lt_mul_of_pos_right hn (zero_lt_iff.2 hwa)
    _ = W.valuation y' := by rw [← map_mul, div_mul_cancel₀ _ ha0]

omit [IsAlgClosed Ω] in
/-- **The near element has the same bound** (Lemma 9.10.2 of the handbook). If `w(y) ≤ w(η - a)` for each `a` algebraic over `K` and `w(η' - η) < w(y)`, then `w(y) ≤ w(η' - a)` for each such `a`. -/
theorem le_valuation_sub_of_near
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) :
    ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η' - a) := by
  intro a ha
  have h : W.valuation ((η' - a) - (η - a)) < W.valuation (η - a) := by
    rw [sub_sub_sub_cancel_right]
    exact hz.trans_le (hdist a ha)
  rw [Valuation.map_eq_of_sub_lt _ h]
  exact hdist a ha

end Field

section Adjoin

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

omit [IsAlgClosed Ω] in
/-- The field `k(S)(η)` is the field `k(S, η)`. -/
theorem mem_adjoin_simple_iff_mem_adjoin_insert (S : Set Ω) (η c : Ω) :
    c ∈ (adjoin k S)⟮η⟯ ↔ c ∈ adjoin k (insert η S) := by
  rw [← Set.union_singleton, ← adjoin_adjoin_left k S {η}, mem_restrictScalars]

/-- **A near element has the same closure, over `k(S)`** (Lemma 9.10.2 of the handbook, in the closure form). Let the value group of `w` be archimedean. Let `w(y) ≤ w(η - a)` for each `a` algebraic over `k(S)`, and let `w(η' - η) < w(y)`. Let `M` be an intermediate field that contains `S` and `η'`, and let each element of `M` be a limit of elements of `k(S, η)`. Then each element of `M` is a limit of elements of `k(S, η')`. -/
theorem limit_adjoin_insert_of_near (S : Set Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {η η' y : Ω} (hdist : ∀ a : Ω, IsAlgebraic (adjoin k S) a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) {M : IntermediateField k Ω} (hS : S ⊆ M)
    (hη' : η' ∈ M)
    (hlim : ∀ a ∈ M, ∀ y' : Ω, y' ≠ 0 →
      ∃ c ∈ adjoin k (insert η S), W.valuation (a - c) < W.valuation y') :
    ∀ a ∈ M, ∀ y' : Ω, y' ≠ 0 →
      ∃ c ∈ adjoin k (insert η' S), W.valuation (a - c) < W.valuation y' := by
  have hle : adjoin k (insert η' S) ≤ M := adjoin_le_iff.2 (Set.insert_subset hη' hS)
  have h := limit_of_near (K := adjoin k S) W harch hdist hz (M := (M : Set Ω))
    (fun a ha d hd => sub_mem ha (hle ((mem_adjoin_simple_iff_mem_adjoin_insert S η' d).1 hd)))
    (fun a ha y' hy' => by
      obtain ⟨c, hc, hac⟩ := hlim a ha y' hy'
      exact ⟨c, (mem_adjoin_simple_iff_mem_adjoin_insert S η c).2 hc, hac⟩)
  intro a ha y' hy'
  obtain ⟨c, hc, hac⟩ := h a ha y' hy'
  exact ⟨c, (mem_adjoin_simple_iff_mem_adjoin_insert S η' c).1 hc, hac⟩

end Adjoin

end ClosurePerturbation

end Singularity
