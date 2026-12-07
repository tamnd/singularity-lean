/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValuedShift.SettingB

/-!
# The translation (c) of Theorem 9.118.9

This file is a step to Target T5 of the milestone S13 (issue #678), for the named statement `Singularity.T5ChangeOfValueBasis.ValuedBasisShift` (Theorem 9.118.9, part 2, of the handbook, Volume 9). It proves step (c) of the proof of Theorem 9.118.9, the translation: Setting B stays true under `s₁ ↦ s₁ - c₁` and `s₂ ↦ s₂ - c₂` with `c₁ ∈ k(y)` and `c₂ ∈ k(y, s₁)`, and a good choice of `c₁` and `c₂` gives the hypothesis `l > C` of Lemma 9.118.7.

* `transcendental_sub`, `adjoin_insert_sub`, `hasFiniteDistance_sub`, `hasTranscendentalApproximationType_sub`: a translation by an element `c` of the base keeps the transcendence, the field, the finite distance and the transcendental type.
* `IsSettingB.sub`: Setting B for `(y, s₁, s₂)` gives Setting B for `(y, s₁ - c₁, s₂ - c₂)`.
* `exists_mem_near`: let `dist(t, E)` be finite and let `w(η) < 1`. Then there is `c₁ ∈ E` with `w(t - c₁) w(η) ≤ w(t - c)` for each `c ∈ E`. In additive notation, `ν(t - c₁) > λ - ν(η)`, where `λ` is the distance. The proof uses that the value group is archimedean.
* `exists_isSmallShift`: let some `ε_j` be nonzero, and let `w(ε_i) < 1` for each `i`. Choose `η` with `η³ = ε_{j₀}`, where `w(ε_{j₀})` is the largest value. Then `c₁, c₂` from `exists_mem_near` and `γ = η` satisfy `IsSmallShift`. In additive notation, `D' < ν(η)`, `D'_2 < ν(η)` and `l = 3 ν(η)`, so `l - C' > ν(η)`.

## References

* Volume 9, Theorem 9.118.9 of the handbook, step (c) of the proof.
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5ValuedShift

open T1DescentAssembly T5Bridge T5Assembly T5ClassO T5SepNGTauTwo T5ChangeOfValueBasis

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-! ### Translations by an element of the base -/

section Translate

/-- A translation by an element of the base keeps the transcendence. -/
theorem transcendental_sub {E : IntermediateField k Ω} {t c : Ω} (hc : c ∈ E)
    (ht : Transcendental E t) : Transcendental E (t - c) := by
  intro h
  apply ht
  have h' := h.isIntegral.add (isIntegral_algebraMap (R := E) (x := (⟨c, hc⟩ : E)))
  have e : t - c + algebraMap E Ω ⟨c, hc⟩ = t := by
    simp
  rw [e] at h'
  exact h'.isAlgebraic

/-- A translation by an element of `k(S)` does not change the field `k(S, t)`. -/
theorem adjoin_insert_sub {S : Set Ω} {t c : Ω} (hc : c ∈ adjoin k S) :
    adjoin k (insert (t - c) S) = adjoin k (insert t S) := by
  have hS : ∀ t' : Ω, adjoin k S ≤ adjoin k (insert t' S) :=
    fun t' => adjoin.mono k _ _ (Set.subset_insert _ _)
  refine le_antisymm ?_ ?_
  · rw [adjoin_le_iff]
    rintro z (rfl | hz)
    · exact sub_mem (subset_adjoin k _ (Set.mem_insert _ _)) (hS t hc)
    · exact subset_adjoin k _ (Set.mem_insert_of_mem _ hz)
  · rw [adjoin_le_iff]
    rintro z (rfl | hz)
    · have h2 := add_mem (subset_adjoin k (insert (z - c) S) (Set.mem_insert (z - c) S))
        (hS (z - c) hc)
      rwa [sub_add_cancel] at h2
    · exact subset_adjoin k _ (Set.mem_insert_of_mem _ hz)

/-- A translation by an element of the base keeps a finite distance. -/
theorem hasFiniteDistance_sub {W : ValuationSubring Ω} {E : IntermediateField k Ω} {t c : Ω}
    (hc : c ∈ E) (h : HasFiniteDistance W E t) : HasFiniteDistance W E (t - c) := by
  obtain ⟨z, hz0, hz⟩ := h
  refine ⟨z, hz0, fun c' hc' => ?_⟩
  rw [sub_sub]
  exact hz _ (add_mem hc hc')

/-- A translation by an element of the base keeps the transcendental type. The polynomial `f` of an algebraic type of `t - d` gives the polynomial `f(X - d)` of an algebraic type of `t`. -/
theorem hasTranscendentalApproximationType_sub {W : ValuationSubring Ω}
    {E : IntermediateField k Ω} {t : Ω} (d : E) (h : HasTranscendentalApproximationType W E t) :
    HasTranscendentalApproximationType W E (t - d) := by
  have e1 : ∀ a : E, t - (d : Ω) - (a : Ω) = t - ((a + d : E) : Ω) := fun a => by
    push_cast
    ring
  have e2 : ∀ a : E, t - (d : Ω) - ((a - d : E) : Ω) = t - (a : Ω) := fun a => by
    push_cast
    ring
  have hno : ∀ c₀ : E, ∃ c : E, W.valuation (t - (d : Ω) - (c : Ω)) <
      W.valuation (t - (d : Ω) - (c₀ : Ω)) := fun c₀ => by
    obtain ⟨c, hc⟩ := h.1 (c₀ + d)
    refine ⟨c - d, ?_⟩
    rw [e2, e1]
    exact hc
  refine ⟨hno, fun hA => h.2 ⟨h.1, ?_⟩⟩
  obtain ⟨-, f, hf⟩ := hA
  refine ⟨f.comp (X - C d), fun c₀ => ?_⟩
  obtain ⟨c, c', h1, h2, h3⟩ := hf (c₀ - d)
  refine ⟨c + d, c' + d, ?_, ?_, ?_⟩
  · rw [← e1, ← e2 c₀]
    exact h1
  · rw [← e1, ← e2 c₀]
    exact h2
  · simpa only [eval_comp, eval_sub, eval_X, eval_C, add_sub_cancel_right] using h3

/-- **The translation keeps Setting B** (Volume 9, Theorem 9.118.9 of the handbook, step (c)). Let `(y, t₁, t₂)` satisfy Setting B, and let `c₁ ∈ k(y)` and `c₂ ∈ k(y, t₁)`. Then `(y, t₁ - c₁, t₂ - c₂)` satisfies Setting B. -/
theorem IsSettingB.sub {W : ValuationSubring Ω} {m : ℕ} {y : Fin m → Ω} {t₁ t₂ c₁ c₂ : Ω}
    (h : IsSettingB k W y t₁ t₂) (hc₁ : c₁ ∈ adjoin k (Set.range y))
    (hc₂ : c₂ ∈ adjoin k (insert t₁ (Set.range y))) :
    IsSettingB k W y (t₁ - c₁) (t₂ - c₂) := by
  have hE : adjoin k (insert (t₁ - c₁) (Set.range y)) = adjoin k (insert t₁ (Set.range y)) :=
    adjoin_insert_sub hc₁
  have hK : adjoin k (insert (t₂ - c₂) (insert (t₁ - c₁) (Set.range y))) =
      adjoin k (insert t₂ (insert t₁ (Set.range y))) := by
    rw [adjoin_insert_eq hE, adjoin_insert_sub hc₂]
  refine
    { ne_zero := h.ne_zero
      free := h.free
      trans₁ := transcendental_sub hc₁ h.trans₁
      trans₂ := ?_
      immediate := ?_
      dist₁ := hasFiniteDistance_sub hc₁ h.dist₁
      dist₂ := ?_
      type₂ := ?_ }
  · rw [hE]
    exact transcendental_sub hc₂ h.trans₂
  · rw [hK]
    exact h.immediate
  · rw [hE]
    exact hasFiniteDistance_sub hc₂ h.dist₂
  · rw [hE]
    exact hasTranscendentalApproximationType_sub ⟨c₂, hc₂⟩ h.type₂

end Translate

/-! ### The choice of the translation -/

section Choice

/-- **A near element of the base** (Volume 9, Theorem 9.118.9 of the handbook, step (c)). Let the value group be archimedean, let `dist(t, E)` be finite and let `w(η) < 1`. Then there is `c₁ ∈ E` with `w(t - c₁) w(η) ≤ w(t - c)` for each `c ∈ E`. Otherwise there are `c_n ∈ E` with `w(t - c_n) ≤ w(t) w(η)^n`, and these values go below the bound of the finite distance. -/
theorem exists_mem_near (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {E : IntermediateField k Ω} {t η : Ω} (hd : HasFiniteDistance W E t)
    (hη : W.valuation η < 1) :
    ∃ c₁ ∈ E, ∀ c ∈ E, W.valuation (t - c₁) * W.valuation η ≤ W.valuation (t - c) := by
  by_contra! hcon
  have hseq : ∀ n : ℕ, ∃ c ∈ E, W.valuation (t - c) ≤ W.valuation t * W.valuation η ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, zero_mem _, by rw [sub_zero, pow_zero, mul_one]⟩
    | succ n ih =>
      obtain ⟨c, hc, hle⟩ := ih
      obtain ⟨c', hc', hlt⟩ := hcon c hc
      refine ⟨c', hc', hlt.le.trans ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle zero_le
  obtain ⟨z, hz0, hz⟩ := hd
  have hz0' : W.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  by_cases ht : t = 0
  · have h0 := hz 0 (zero_mem _)
    rw [ht, sub_zero, map_zero] at h0
    exact hz0' (le_antisymm h0 zero_le)
  have ht0 : W.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  obtain ⟨n, hn⟩ := harch η (z / t) hη (div_ne_zero hz0 ht)
  obtain ⟨c, hc, hle⟩ := hseq n
  have h1 := (hz c hc).trans hle
  rw [map_div₀] at hn
  have h2 : W.valuation t * W.valuation η ^ n < W.valuation z := by
    have h3 := mul_lt_mul_of_pos_left hn (zero_lt_iff.2 ht0)
    rwa [mul_div_cancel₀ _ ht0] at h3
  exact absurd (h1.trans_lt h2) (lt_irrefl _)

/-- **The translation (c) of Theorem 9.118.9** (Volume 9, Theorem 9.118.9 of the handbook, step (c)). Let `(y, s₁, s₂)` satisfy Setting B, let `w(ε_i) < 1` for each `i`, and let some `ε_j` be nonzero. Then there are `c₁ ∈ k(y)`, `c₂ ∈ k(y, s₁)` and `γ` such that `(y, s₁ - c₁, s₂ - c₂)` and `ε` satisfy `IsSmallShift` with `γ`. Take `η` with `η³ = ε_{j₀}`, where `w(ε_{j₀})` is the largest value, put `γ = η`, and choose `c₁` and `c₂` by `exists_mem_near`. -/
theorem exists_isSmallShift [IsAlgClosed Ω] (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {m : ℕ} {y : Fin m → Ω} {s₁ s₂ : Ω} (hB : IsSettingB k W y s₁ s₂) (ε : Fin m → Ω)
    (hε1 : ∀ i, W.valuation (ε i) < 1) {j : Fin m} (hj : ε j ≠ 0) :
    ∃ c₁ ∈ adjoin k (Set.range y), ∃ c₂ ∈ adjoin k (insert s₁ (Set.range y)), ∃ γ : Ω,
      IsSmallShift k W y (s₁ - c₁) (s₂ - c₂) ε γ := by
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => W.valuation (ε i))
    ⟨j, Finset.mem_univ _⟩
  have hmax' : ∀ i, W.valuation (ε i) ≤ W.valuation (ε j₀) := fun i => hmax i (Finset.mem_univ _)
  have hj₀ : ε j₀ ≠ 0 := by
    intro h0
    have := hmax' j
    rw [h0, map_zero] at this
    exact hj ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (ε j₀) (by norm_num : 0 < 3)
  have hη3 : W.valuation η ^ 3 = W.valuation (ε j₀) := by rw [← map_pow, hη]
  have hη1 : W.valuation η < 1 := by
    by_contra! h1
    have := one_le_pow₀ (n := 3) h1
    rw [hη3] at this
    exact absurd (hε1 j₀) (not_lt.2 this)
  have hη0 : η ≠ 0 := by
    rintro rfl
    exact hj₀ (by rw [← hη, zero_pow (by norm_num)])
  obtain ⟨c₁, hc₁, h₁⟩ := exists_mem_near W harch hB.dist₁ hη1
  obtain ⟨c₂, hc₂, h₂⟩ := exists_mem_near W harch hB.dist₂ hη1
  refine ⟨c₁, hc₁, c₂, hc₂, η, hη1, hη0, (s₁ - c₁) * η, (s₂ - c₂) * η, fun c hc => ?_,
    fun c hc => ?_, fun i => ?_⟩
  · rw [map_mul, sub_sub]
    exact h₁ _ (add_mem hc₁ hc)
  · rw [adjoin_insert_sub hc₁] at hc
    rw [map_mul, sub_sub]
    exact h₂ _ (add_mem hc₂ hc)
  · have e : W.valuation η * (W.valuation ((s₁ - c₁) * η) * W.valuation ((s₂ - c₂) * η)) =
        W.valuation η ^ 3 * (W.valuation (s₁ - c₁) * W.valuation (s₂ - c₂)) := by
      rw [map_mul, map_mul, pow_three]
      ac_rfl
    rw [e, hη3]
    exact mul_le_mul_of_nonneg_right (hmax' i) zero_le

end Choice

end T5ValuedShift

end Singularity
