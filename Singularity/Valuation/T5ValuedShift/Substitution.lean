/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValuedShift.SettingB

/-!
# Lemma 9.118.7, the two-level substitution

This file is a step to Target T5 of the milestone S13 (issue #678), for the named statement `Singularity.T5ChangeOfValueBasis.ValuedBasisShift` (Theorem 9.118.9, part 2, of the handbook, Volume 9). It states Lemma 9.118.7 of the handbook inside `Ω` as the named statement `TwoLevelSubstitution`.

* `TwoLevelSubstitution` (a named statement, Lemma 9.118.7): in Setting B, with `ε_i ∈ N₂` and `l > C`, the substitution `y_i ↦ y_i (1 + ε_i)`, `s₁ ↦ s₁`, `s₂ ↦ s₂` is a valued `k`-embedding `σ` of `K = k(y, s₁, s₂)` into `Ω`, and `w(σ b - b) ≤ w(γ) w(b)` for each `b ∈ K`.

## The statement inside `Ω`

The handbook states Lemma 9.118.7 inside the Hahn field `ℍ = k((u^{QΓ}))`. It embeds `K^ac` into `ℍ` by a valued embedding with `y_i ↦ u_i`. This embedding comes from Kaplansky's uniqueness theorem for maximal immediate extensions [Kap42, Theorem 5], which is not in Lean. Here `Ω` is an algebraic closure of `K`, so `Ω = K^ac`. If `ε_i ∈ N₂ ⊆ Ω`, then the image of `σ` lies in the image of `K^ac`, and the pull back of the map of the handbook along the embedding is the map `σ` of `TwoLevelSubstitution`. The statement `IsSmallShift` gives `l - C ≥ ν(γ) > 0` (see `Singularity.T5ValuedShift.IsSmallShift`), so the estimate `ν(σ b - b) ≥ ν(b) + l - C` of the handbook gives the estimate here. So `TwoLevelSubstitution` follows from Lemma 9.118.7 and the embedding.

## References

* Volume 9, Section 9.118, Setting B and Lemma 9.118.7 of the handbook.
* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 5.
-/

open IntermediateField

universe u

namespace Singularity

namespace T5ValuedShift

open T1DescentAssembly T5Bridge T5Assembly T5ClassO T5SepNGTauTwo T5ChangeOfValueBasis

/-- **The two-level substitution** (Volume 9, Lemma 9.118.7 of the handbook), inside `Ω`. Let `(x, t₁, t₂)` be the data of T5-R with `τ = 2`, let `N₂` be the henselization of `F` in `Ω`, and let `y` be a value basis of `N₂`. Let `(y, s₁, s₂)` satisfy Setting B, with `N₂` the henselization of `K = k(y, s₁, s₂)`. Let `ε_i ∈ N₂` with `w(ε_i) < 1`, and let `ε` and `γ` satisfy `IsSmallShift`, so that `l > C`. Then there is a valued `k`-embedding `σ : K → Ω` with `σ(y_i) = y_i (1 + ε_i)`, `σ(s₁) = s₁`, `σ(s₂) = s₂` and `w(σ b - b) ≤ w(γ) w(b)` for each `b ∈ K`.

The statement is proved in the handbook but not in Lean (formalization-open). The handbook builds `σ` in three levels: on Laurent polynomials in `y` (Step 1), on `k(y, s₁)` through a pseudo-Cauchy sequence of the transcendental type with the limit `s₁` (Step 2), and on `K` through such a sequence with the limit `s₂` (Steps 3 and 4). It works inside the Hahn field `ℍ`, through the embedding of Kaplansky's uniqueness theorem [Kap42, Theorem 5]. -/
def TwoLevelSubstitution (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ → ∀ y : Fin m → Ω,
          IsValueBasisIn F W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) y →
          ∀ s₁ s₂ : Ω, IsSettingB k W y s₁ s₂ →
            IsHenselizationIn W.valuation (adjoin k (insert s₂ (insert s₁ (Set.range y))))
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
            ∀ ε : Fin m → Ω,
            (∀ i, ε i ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
            (∀ i, W.valuation (ε i) < 1) → ∀ γ : Ω, IsSmallShift k W y s₁ s₂ ε γ →
            ∃ σ : adjoin k (insert s₂ (insert s₁ (Set.range y))) →ₐ[k] Ω,
              (∀ b, W.valuation (σ b) = W.valuation (b : Ω)) ∧
              (∀ i (h : y i ∈ adjoin k (insert s₂ (insert s₁ (Set.range y)))),
                σ ⟨y i, h⟩ = y i * (1 + ε i)) ∧
              (∀ h : s₁ ∈ adjoin k (insert s₂ (insert s₁ (Set.range y))), σ ⟨s₁, h⟩ = s₁) ∧
              (∀ h : s₂ ∈ adjoin k (insert s₂ (insert s₁ (Set.range y))), σ ⟨s₂, h⟩ = s₂) ∧
              ∀ b, W.valuation (σ b - b) ≤ W.valuation γ * W.valuation (b : Ω)

end T5ValuedShift

end Singularity
