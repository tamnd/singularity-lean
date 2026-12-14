/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValuedShift.Extension

/-!
# Setting B and Lemma 9.118.6

This file is a step to Target T5 of the milestone S13 (issue #678), for the named statement `Singularity.T5ChangeOfValueBasis.ValuedBasisShift` (Theorem 9.118.9, part 2, of the handbook, Volume 9). It states Setting B of Section 9.118 inside `Ω` and Lemma 9.118.6, an `HGP_y` gives Setting B.

* `IsSettingB`: Setting B for the data `(y, t₁, t₂)` in `Ω`. The values of `y` are free, `t₁` is transcendental over `K₀ = k(y)`, `t₂` is transcendental over `K₀(t₁)`, the field `K = K₀(t₁, t₂)` is immediate over `K₀`, the distances `λ₁ = dist(t₁, K₀)` and `λ₂ = dist(t₂, K₀(t₁))` are finite, and `t₂` has the transcendental type over `K₀(t₁)`.
* `IsSmallShift`: the hypothesis `l > C` of Lemma 9.118.7, with a bound `γ` for the gain `l - C`.
* `HGPSettingB` (a named statement, Lemma 9.118.6): an `HGP_y` `(s₁, s₂)` of `N₂` gives the transcendence of `s₁` over `k(y)`, the two finite distances and the transcendental type of `s₂`. These are the parts of Setting B that need full `p`-degree (Theorem 9.85.3) and Lemma 9.118.2.
* `isImmediateOver_of_le`: each field between `k(y)` and `N₂` is immediate over `k(y)`, for a value basis `y` of `N₂`.
* `isSettingB_of_hgpSettingB`: `HGPSettingB` gives Setting B. The other parts of Setting B are proved here: the free values and the immediacy come from the value basis, and the transcendence of `s₂` is part of the `HGP_y`.

## The hypothesis `l > C`

In additive notation, `l = min ν(ε_i)`, `μ_j = ν(t_j)` and `C = λ₁ - μ₁ + λ₂ - μ₂`. The statement `IsSmallShift` asks for `γ ≠ 0` with `ν(γ) > 0` and for `e₁, e₂` with `ν(e₁) ≥ ν(t₁ - c)` for each `c ∈ K₀`, `ν(e₂) ≥ ν(t₂ - c)` for each `c ∈ K₀(t₁)`, and `ν(ε_i) + μ₁ + μ₂ ≥ ν(γ) + ν(e₁) + ν(e₂)`. Then `ν(e_j) ≥ λ_j`, so `l - C ≥ ν(γ) > 0`. So `IsSmallShift` implies `l > C`, and the estimate `ν(σ b - b) ≥ ν(b) + l - C` of Lemma 9.118.7 gives `ν(σ b - b) ≥ ν(b) + ν(γ)`.

## References

* Volume 9, Section 9.118, Setting B and Lemma 9.118.6 of the handbook.
-/

open IntermediateField

universe u

namespace Singularity

namespace T5ValuedShift

open T1DescentAssembly T5Bridge T5Assembly T5ClassO T5SepNGTauTwo T5ChangeOfValueBasis

/-! ### Setting B -/

section Defs

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **Setting B** (Volume 9, Section 9.118, Setting B, of the handbook), inside `Ω`. Let `K₀ = k(y)` and `K = K₀(t₁, t₂)`. The values of `y` are free, `t₁` is transcendental over `K₀` and `t₂` over `K₀(t₁)`, the field `K` is immediate over `K₀`, the distances `λ₁ = dist(t₁, K₀)` and `λ₂ = dist(t₂, K₀(t₁))` are finite, and `t₂` has the transcendental type over `K₀(t₁)`. -/
structure IsSettingB (W : ValuationSubring Ω) {m : ℕ} (y : Fin m → Ω) (t₁ t₂ : Ω) : Prop where
  /-- The elements of `y` are not zero. -/
  ne_zero : ∀ i, y i ≠ 0
  /-- The values of `y` are free. -/
  free : HasFreeValues W y
  /-- The element `t₁` is transcendental over `K₀`. -/
  trans₁ : Transcendental (adjoin k (Set.range y)) t₁
  /-- The element `t₂` is transcendental over `K₀(t₁)`. -/
  trans₂ : Transcendental (adjoin k (insert t₁ (Set.range y))) t₂
  /-- The field `K` is immediate over `K₀`. -/
  immediate : IsImmediateOver W (adjoin k (Set.range y))
    (adjoin k (insert t₂ (insert t₁ (Set.range y))))
  /-- The distance `λ₁` is finite. -/
  dist₁ : HasFiniteDistance W (adjoin k (Set.range y)) t₁
  /-- The distance `λ₂` is finite. -/
  dist₂ : HasFiniteDistance W (adjoin k (insert t₁ (Set.range y))) t₂
  /-- The element `t₂` has the transcendental type over `K₀(t₁)`. -/
  type₂ : HasTranscendentalApproximationType W (adjoin k (insert t₁ (Set.range y))) t₂

/-- **The hypothesis `l > C` of Lemma 9.118.7** (Volume 9, Lemma 9.118.7 of the handbook), with a bound `γ` for the gain. The element `γ ≠ 0` has `w(γ) < 1`, and there are `e₁, e₂` with `w(e₁) ≤ w(t₁ - c)` for each `c ∈ K₀`, `w(e₂) ≤ w(t₂ - c)` for each `c ∈ K₀(t₁)`, and `w(ε_i) w(t₁) w(t₂) ≤ w(γ) w(e₁) w(e₂)` for each `i`. In additive notation this gives `l - C ≥ ν(γ) > 0`. -/
def IsSmallShift (W : ValuationSubring Ω) {m : ℕ} (y : Fin m → Ω) (t₁ t₂ : Ω) (ε : Fin m → Ω)
    (γ : Ω) : Prop :=
  W.valuation γ < 1 ∧ γ ≠ 0 ∧ ∃ e₁ e₂ : Ω,
    (∀ c ∈ adjoin k (Set.range y), W.valuation e₁ ≤ W.valuation (t₁ - c)) ∧
    (∀ c ∈ adjoin k (insert t₁ (Set.range y)), W.valuation e₂ ≤ W.valuation (t₂ - c)) ∧
    ∀ i, W.valuation (ε i) * (W.valuation t₁ * W.valuation t₂) ≤
      W.valuation γ * (W.valuation e₁ * W.valuation e₂)

end Defs

/-! ### Lemma 9.118.6 -/

/-- **An `HGP_y` gives Setting B** (Volume 9, Lemma 9.118.6 of the handbook), the parts that need full `p`-degree. Let `(x, t₁, t₂)` be the data of T5-R with `τ = 2`, let `N₂` be the henselization of `F` in `Ω`, and let `(s₁, s₂)` be an `HGP_y` of `N₂` for a value basis `y ∈ N₂^m`. Then `s₁` is transcendental over `k(y)`, the distances `dist(s₁, k(y))` and `dist(s₂, k(y, s₁))` are finite, and `s₂` has the transcendental type over `k(y, s₁)`.

The statement is proved in the handbook but not in Lean (formalization-open). The transcendence comes from the transcendence degree `m + 2` of `N₂`. The finite distance of `s₁` comes from full `p`-degree at `τ = 2` (Lemma 9.118.1) and Theorem 9.85.3 for the `p`-degree of a completion. The type and the distance of `s₂` come from Lemma 9.118.2 (Theorem 7.2.12), because `s₂` is good over `k(y, s₁)`. -/
def HGPSettingB (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ → ∀ y : Fin m → Ω,
          IsValueBasisIn F W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) y →
          ∀ s₁ s₂ : Ω, IsHenselianGoodPairFor k F W y s₁ s₂ →
            Transcendental (adjoin k (Set.range y)) s₁ ∧
              HasFiniteDistance W (adjoin k (Set.range y)) s₁ ∧
              HasFiniteDistance W (adjoin k (insert s₁ (Set.range y))) s₂ ∧
              HasTranscendentalApproximationType W (adjoin k (insert s₁ (Set.range y))) s₂

section Data

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed Ω] in
/-- A Laurent monomial in `y` lies in `k(y)`. -/
theorem laurentMonomial_mem_adjoin (y : Fin m → Ω) (a : Fin m → ℤ) :
    laurentMonomial y a ∈ adjoin k (Set.range y) :=
  prod_mem fun i _ => zpow_mem (subset_adjoin k _ (Set.mem_range_self i)) _

/-- **The fields between `k(y)` and `N₂` are immediate over `k(y)`** (Volume 9, Lemma 9.118.6 of the handbook, the first step). Let `y` be a value basis of `N₂`, and let `L ⊆ N₂`. Then `L` is immediate over `k(y)`: each value of `N₂` is the value of a Laurent monomial in `y`, and each element of value 1 has a residue in `k`. -/
theorem isImmediateOver_of_le (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hR : IsRationalSecondLevel k V x t₁ t₂) {y : Fin m → Ω}
    (hy : IsValueBasisIn F W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) y)
    {L : IntermediateField k Ω}
    (hL : L ≤ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    IsImmediateOver W (adjoin k (Set.range y)) L := by
  have hI := T5Exchange.isImmediateOver_henselization hW hV
    (T5ConditionC.isImmediateOver_of_rationalSecondLevel hR ⊤)
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨c, hc, hzc⟩ := hI.1 z (hL hz)
    have hle : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤
        (IsScalarTower.toAlgHom k F Ω).fieldRange := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨x i, rfl⟩
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 (hle hc)
    by_cases hf : f = 0
    · refine ⟨0, zero_mem _, ?_⟩
      rw [hzc, hf, map_zero]
    obtain ⟨a, ha⟩ := exists_valuation_eq_of_isValueBasisIn hy hf
    exact ⟨laurentMonomial y a, laurentMonomial_mem_adjoin y a, hzc.trans ha⟩
  · obtain ⟨r, -, hr⟩ := exists_residue_eq hW hk hV hR (hL hz) hz1
    exact ⟨algebraMap k Ω r, IntermediateField.algebraMap_mem _ r, hr⟩

variable {p : ℕ}

/-- **Lemma 9.118.6 from `HGPSettingB`** (Volume 9, Lemma 9.118.6 of the handbook). The named statement `HGPSettingB` gives Setting B for `(y, s₁, s₂)`. The free values, the immediacy and the transcendence of `s₂` are proved here. -/
theorem isSettingB_of_hgpSettingB (h : HGPSettingB.{u} p) (hp : p.Prime) [IsAlgClosed k]
    [CharP k p] (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hR : IsRationalSecondLevel k V x t₁ t₂)
    (hτ : ¬ HasTauOne k W x t₁ t₂) {y : Fin m → Ω}
    (hy : IsValueBasisIn F W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) y)
    {s₁ s₂ : Ω} (hs : IsHenselianGoodPairFor k F W y s₁ s₂) : IsSettingB k W y s₁ s₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hR hτ y hy s₁ s₂ hs
  exact
    { ne_zero := hy.2.1
      free := hasFreeValues_of_isValueBasisIn hy
      trans₁ := h1
      trans₂ := hs.2.2.1
      immediate := isImmediateOver_of_le hW hk hV hR hy hs.2.2.2.1.le
      dist₁ := h2
      dist₂ := h3
      type₂ := h4 }

end Data

end T5ValuedShift

end Singularity
