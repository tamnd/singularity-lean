/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValuedShift.Translation
import Singularity.Valuation.T5ValuedShift.Substitution
import Singularity.Valuation.T5ValuedShift.Generation

/-!
# The proof of Theorem 9.118.9, part 2, from the named statements

This file is a step to Target T5 of the milestone S13 (issue #678). It proves the named statement `Singularity.T5ChangeOfValueBasis.ValuedBasisShift` (Theorem 9.118.9, part 2, of the handbook, Volume 9) from four named statements, one for each open step of the handbook proof.

* `valuedBasisShift_of_generation`: `HGPSettingB` (Lemma 9.118.6), `TwoLevelSubstitution` (Lemma 9.118.7), `HenselizationEmbedding` (Theorem 4.2.11, part 1) and `DenseHenselizationEq` (Lemma 9.118.8, the last step) give `ValuedBasisShift`.
* `changeOfValueBasis_of_generation`: the same four statements give (BC), `Singularity.T5ChangeOfValueBasis.ChangeOfValueBasis`.

## The proof

Let `N₂` be the henselization of `F` in `Ω`, and let `(s₁, s₂)` be an `HGP_y`. If each `ε_i` is zero, the identity is the automorphism. Otherwise:

1. `HGPSettingB` gives Setting B for `(y, s₁, s₂)` (Lemma 9.118.6).
2. The translation (c) of Theorem 9.118.9 gives `c₁ ∈ k(y)` and `c₂ ∈ k(y, s₁)` such that `(y, s₁ - c₁, s₂ - c₂)` satisfies Setting B and `l > C`. The field `K = k(y, s₁ - c₁, s₂ - c₂)` is `k(y, s₁, s₂)`, so `N₂` is its henselization.
3. `TwoLevelSubstitution` gives the valued embedding `σ₀ : K → Ω` with `σ₀(y_i) = y_i (1 + ε_i)` and the estimate (Lemma 9.118.7).
4. `HenselizationEmbedding` extends `σ₀` to `τ : N₂ → Ω`, with `τ(N₂) = N'` the henselization of `σ₀(K)` (Lemma 9.118.8, part 1). The estimate passes to `N₂` by density. The field `σ₀(K)` lies in `N₂`, so `N' ⊆ N₂`, and the iteration puts `N₂` in the closure of `N'`. Then `DenseHenselizationEq` gives `N' = N₂` (Lemma 9.118.8, part 2).
5. The valued automorphism `τ` of `N₂` extends to a valued automorphism of `Ω` (`Singularity.T5ValuedShift.exists_algEquiv_extend`).

## References

* Volume 9, Theorem 9.118.9 and Lemmas 9.118.6 to 9.118.8 of the handbook.
-/

open IntermediateField

universe u

namespace Singularity

namespace T5ValuedShift

open T1DescentAssembly T5Bridge T5Assembly T5ClassO T5SepNGTauTwo T5ChangeOfValueBasis

variable {p : ℕ}

/-- **Theorem 9.118.9, part 2, from the named statements** (Volume 9, Theorem 9.118.9, part 2, of the handbook). Lemma 9.118.6 (`HGPSettingB`), Lemma 9.118.7 (`TwoLevelSubstitution`), Theorem 4.2.11, part 1 (`HenselizationEmbedding`) and the last step of Lemma 9.118.8 (`DenseHenselizationEq`) give `ValuedBasisShift`. The translation (c), the estimate on `N₂`, the iteration and the extension to `Ω` are proved here.

This is not a proof of `ValuedBasisShift`: the four hypotheses are not proved. -/
theorem valuedBasisShift_of_generation (hB : HGPSettingB.{u} p)
    (hS : TwoLevelSubstitution.{u} p) (hE : HenselizationEmbedding.{u})
    (hD : DenseHenselizationEq.{u} p) : ValuedBasisShift.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hR hτ y hy s₁ s₂ hs ε hεN hε1
  set N₂ := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange with hN₂
  by_cases h0 : ∀ i, ε i = 0
  · refine ⟨AlgEquiv.refl, fun a => rfl, ?_, fun i => by simp [h0 i]⟩
    ext a
    simp [IntermediateField.mem_map]
  obtain ⟨j, hj⟩ := not_forall.1 h0
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ,
      W.valuation e ^ n < W.valuation y := fun e y he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  -- Step 1, Lemma 9.118.6.
  have hSB := isSettingB_of_hgpSettingB hB hp hW hk hV hR hτ hy hs
  -- Step 2, the translation.
  obtain ⟨c₁, hc₁, c₂, hc₂, γ, hsmall⟩ := exists_isSmallShift W harch hSB ε hε1 hj
  have hSB' := hSB.sub hc₁ hc₂
  have hE₁ : adjoin k (insert (s₁ - c₁) (Set.range y)) = adjoin k (insert s₁ (Set.range y)) :=
    adjoin_insert_sub hc₁
  have hKK : adjoin k (insert (s₂ - c₂) (insert (s₁ - c₁) (Set.range y))) =
      adjoin k (insert s₂ (insert s₁ (Set.range y))) := by
    rw [adjoin_insert_eq hE₁, adjoin_insert_sub hc₂]
  set K := adjoin k (insert (s₂ - c₂) (insert (s₁ - c₁) (Set.range y))) with hK
  have hKN : IsHenselizationIn W.valuation K N₂ := by
    rw [hKK]
    exact hs.2.2.2.1
  -- Step 3, Lemma 9.118.7.
  obtain ⟨σ₀, hσ₀v, hσ₀y, hσ₀1, hσ₀2, hσ₀est⟩ :=
    hS hp k F Ω V W hW hk hV m x t₁ t₂ hR hτ y hy (s₁ - c₁) (s₂ - c₂) hSB' hKN ε hεN hε1 γ
      hsmall
  -- Step 4, Lemma 9.118.8.
  obtain ⟨τ', hτv, hτσ, hτH⟩ := hE k Ω W K N₂ hKN σ₀ hσ₀v
  have hdense : ∀ b ∈ N₂, ∀ z : Ω, z ≠ 0 → ∃ c ∈ K, W.valuation (b - c) < W.valuation z := by
    intro b hb z hz
    rw [← (henselization_eq_iff W.valuation K N₂).2 hKN] at hb
    exact exists_valuation_sub_lt_of_mem_henselization W harch K hb hz
  have hest : ∀ b, W.valuation (τ' b - b) ≤ W.valuation γ * W.valuation (b : Ω) :=
    valuation_sub_le_of_dense W hKN.le hdense τ' hτv hsmall.2.1 hsmall.1
      (fun c hc => by
        have := hτσ ⟨c, hc⟩
        rw [show inclusion hKN.le ⟨c, hc⟩ = ⟨c, hKN.le hc⟩ from rfl] at this
        rw [this]
        exact hσ₀est ⟨c, hc⟩)
  have hσ₀N : σ₀.fieldRange ≤ N₂ := by
    apply fieldRange_le_of_adjoin
    rintro s (rfl | rfl | ⟨i, rfl⟩)
    · rw [hσ₀2]
      exact hKN.le (subset_adjoin k _ (Set.mem_insert _ _))
    · rw [hσ₀1]
      exact hKN.le (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [hσ₀y]
      exact mul_mem (hy.1 i) (add_mem (one_mem _) (hεN i))
  have hN'N : τ'.fieldRange ≤ N₂ := hτH.le_of_isHenselianIn N₂ hKN.isHenselianIn hσ₀N
  have hclos := exists_mem_sub_lt_of_valuation_sub_le W harch τ' hN'N hsmall.1 hest
  have heq : τ'.fieldRange = N₂ :=
    hD hp k F Ω V W hW hk hV m x t₁ t₂ hR hτ y hy (s₁ - c₁) (s₂ - c₂) hSB' hKN σ₀ hσ₀v
      τ'.fieldRange hτH hN'N hclos
  -- Step 5, the extension to `Ω`.
  have : Algebra.IsAlgebraic N₂ Ω := T1TameComponent.isAlgebraic_henselization
  obtain ⟨σ, hσv, hσN, hσf⟩ := exists_algEquiv_extend W N₂ hKN.isHenselianIn τ' hτv heq
  refine ⟨σ, hσv, hσN, fun i => ?_⟩
  have hyK : y i ∈ K := subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have h1 := hσf ⟨y i, hKN.le hyK⟩
  have h2 := hτσ ⟨y i, hyK⟩
  rw [show inclusion hKN.le ⟨y i, hyK⟩ = ⟨y i, hKN.le hyK⟩ from rfl] at h2
  rw [show y i = ((⟨y i, hKN.le hyK⟩ : N₂) : Ω) from rfl, h1, h2, hσ₀y i hyK]

/-- **(BC) from the named statements** (Volume 9, Theorem 9.118.9 and Corollary 9.118.10 of the handbook). The four named statements of `valuedBasisShift_of_generation` give `ChangeOfValueBasis`.

This is not a proof of (BC): the four hypotheses are not proved. -/
theorem changeOfValueBasis_of_generation (hB : HGPSettingB.{u} p)
    (hS : TwoLevelSubstitution.{u} p) (hE : HenselizationEmbedding.{u})
    (hD : DenseHenselizationEq.{u} p) : ChangeOfValueBasis.{u} p :=
  changeOfValueBasis_of_valuedBasisShift (valuedBasisShift_of_generation hB hS hE hD)

end T5ValuedShift

end Singularity
