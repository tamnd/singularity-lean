/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValuedShift.SettingB

/-!
# Lemma 9.118.8, the Generation Lemma

This file is a step to Target T5 of the milestone S13 (issue #678), for the named statement `Singularity.T5ChangeOfValueBasis.ValuedBasisShift` (Theorem 9.118.9, part 2, of the handbook, Volume 9). It splits Lemma 9.118.8 of the handbook into two named statements and three proved steps.

* `HenselizationEmbedding` (a named statement, Theorem 4.2.11, part 1): a valued `k`-embedding of `K` into the algebraically closed field `Ω` extends to a valued `k`-embedding of the henselization `H` of `K`, and the image of `H` is a henselization of the image of `K`.
* `valuation_sub_le_of_dense` (proved): the estimate `w(σ b - b) ≤ w(γ) w(b)` on `K` passes to a field `H` in the closure of `K`. This is the estimate (**) of the proof of Lemma 9.118.8.
* `fieldRange_le_of_adjoin` (proved): if `σ` maps the generators of `k(S)` into `N`, then it maps `k(S)` into `N`.
* `exists_mem_sub_lt_of_valuation_sub_le` (proved): if `σ` maps `N` into `N` and `w(σ b - b) ≤ w(γ) w(b)` on `N` with `w(γ) < 1`, then `N` lies in the closure of `σ(N)`. This is the iteration `b_{j + 1} = b_j - σ(b_j)` of the proof of Lemma 9.118.8, part 2. It uses that the value group is archimedean.
* `DenseHenselizationEq` (a named statement, the last step of Lemma 9.118.8, part 2): let `N'` be the henselization of `σ(K)`, with `N' ⊆ N₂` and `N₂` in the closure of `N'`. Then `N' = N₂`. The handbook proves this with Theorem 9.113.15 and the transcendence degree.

## References

* Volume 9, Lemma 9.118.8 and Theorem 4.2.11 of the handbook.
* Volume 9, Theorem 9.113.15 of the handbook.
-/

open IntermediateField

universe u

namespace Singularity

namespace T5ValuedShift

open T1DescentAssembly T5Bridge T5Assembly T5ClassO T5SepNGTauTwo T5ChangeOfValueBasis

/-! ### The named statements -/

/-- **The universal property of the henselization for embeddings** (Volume 9, Theorem 4.2.11, part 1, of the handbook). Let `Ω` be algebraically closed with the valuation ring `W`, and let `H` be a henselization of `K` in `Ω`. Let `σ : K → Ω` be a valued `k`-embedding. Then `σ` extends to a valued `k`-embedding `τ : H → Ω`, and `τ(H)` is a henselization of `σ(K)` in `Ω`.

The statement is proved in the handbook but not in Lean (formalization-open). The valuation ring `W` of the algebraically closed field `Ω` is henselian, so `σ` extends in a unique way to `H` (Theorem 4.2.11, part 1). The image of `H` is a henselization of `σ(K)`, since `σ` is a valued isomorphism of `K` onto `σ(K)`. The value of `τ(b)` is the value of `b`, since `H` is immediate over `K`. -/
def HenselizationEmbedding : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)
    (K H : IntermediateField k Ω) (hKH : IsHenselizationIn W.valuation K H),
    ∀ σ : K →ₐ[k] Ω, (∀ b, W.valuation (σ b) = W.valuation (b : Ω)) →
      ∃ τ : H →ₐ[k] Ω, (∀ b, W.valuation (τ b) = W.valuation (b : Ω)) ∧
        (∀ b : K, τ (inclusion hKH.le b) = σ b) ∧
        IsHenselizationIn W.valuation σ.fieldRange τ.fieldRange

/-- **The henselization of the image is all of `N₂`** (Volume 9, Lemma 9.118.8, part 2, of the handbook, the last step). Let `(x, t₁, t₂)` be the data of T5-R with `τ = 2`, let `N₂` be the henselization of `F` in `Ω`, and let `y` be a value basis of `N₂`. Let `(y, s₁, s₂)` satisfy Setting B, with `N₂` the henselization of `K = k(y, s₁, s₂)`. Let `σ : K → Ω` be a valued `k`-embedding, and let `N'` be a henselization of `σ(K)`. Assume that `N' ⊆ N₂` and that `N₂` lies in the closure of `N'`. Then `N' = N₂`.

The statement is proved in the handbook but not in Lean (formalization-open). The closure `L` of `N₂` is a completion of `K` and of `F`, so `[L : L^p] = p^{m + 2}` (full `p`-degree at `τ = 2`). The field `σ(K)` is purely transcendental of transcendence degree `m + 2` over `k`, so `[N' : N'^p] = p^{m + 2}`. The field `N'` is henselian and dense in `L`. Theorem 9.113.15 says that `N'` is relatively algebraically closed in `L`. The field `N₂` is algebraic over `N'`, because both have transcendence degree `m + 2`. So `N₂ ⊆ N'`. -/
def DenseHenselizationEq (p : ℕ) : Prop :=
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
            ∀ σ : adjoin k (insert s₂ (insert s₁ (Set.range y))) →ₐ[k] Ω,
              (∀ b, W.valuation (σ b) = W.valuation (b : Ω)) →
            ∀ N' : IntermediateField k Ω, IsHenselizationIn W.valuation σ.fieldRange N' →
              N' ≤ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange →
              (∀ b ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
                ∀ z : Ω, z ≠ 0 → ∃ c ∈ N', W.valuation (b - c) < W.valuation z) →
              N' = henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange

/-! ### The proved steps -/

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **The estimate passes to the closure** (Volume 9, Lemma 9.118.8 of the handbook, the estimate (**)). Let `K ⊆ H`, let `H` lie in the closure of `K`, and let `τ : H → Ω` be a valued `k`-embedding. Let `γ ≠ 0` with `w(γ) < 1`, and let `w(τ c - c) ≤ w(γ) w(c)` for each `c ∈ K`. Then `w(τ b - b) ≤ w(γ) w(b)` for each `b ∈ H`. Take `c ∈ K` with `w(b - c) < w(γ b)`. Then `w(c) = w(b)`, and `τ b - b = τ(b - c) + (τ c - c) + (c - b)`. -/
theorem valuation_sub_le_of_dense (W : ValuationSubring Ω) {K H : IntermediateField k Ω}
    (hKH : K ≤ H)
    (hdense : ∀ b ∈ H, ∀ z : Ω, z ≠ 0 → ∃ c ∈ K, W.valuation (b - c) < W.valuation z)
    (τ : H →ₐ[k] Ω) (hτ : ∀ b, W.valuation (τ b) = W.valuation (b : Ω)) {γ : Ω} (hγ0 : γ ≠ 0)
    (hγ1 : W.valuation γ < 1)
    (hK : ∀ c (hc : c ∈ K), W.valuation (τ ⟨c, hKH hc⟩ - c) ≤ W.valuation γ * W.valuation c)
    (b : H) : W.valuation (τ b - b) ≤ W.valuation γ * W.valuation (b : Ω) := by
  by_cases hb : (b : Ω) = 0
  · have hb' : b = 0 := Subtype.ext hb
    subst hb'
    simp
  obtain ⟨c, hc, hlt⟩ := hdense b b.2 (γ * b) (mul_ne_zero hγ0 hb)
  rw [map_mul] at hlt
  have hle : W.valuation γ * W.valuation (b : Ω) ≤ W.valuation (b : Ω) :=
    mul_le_of_le_one_left zero_le hγ1.le
  have hcb : W.valuation c = W.valuation (b : Ω) := by
    apply Valuation.map_eq_of_sub_lt
    rw [← Valuation.map_neg, neg_sub]
    exact hlt.trans_le hle
  have h1 : W.valuation (τ b - τ ⟨c, hKH hc⟩) < W.valuation γ * W.valuation (b : Ω) := by
    rw [← map_sub, hτ]
    exact hlt
  have h2 : W.valuation (τ ⟨c, hKH hc⟩ - c) ≤ W.valuation γ * W.valuation (b : Ω) := by
    rw [← hcb]
    exact hK c hc
  have h3 : W.valuation (c - (b : Ω)) < W.valuation γ * W.valuation (b : Ω) := by
    rw [← Valuation.map_neg, neg_sub]
    exact hlt
  have e : τ b - (b : Ω) = (τ b - τ ⟨c, hKH hc⟩) + (τ ⟨c, hKH hc⟩ - c) + (c - (b : Ω)) := by
    ring
  rw [e]
  refine (Valuation.map_add_le _ (Valuation.map_add_le _ h1.le h2) h3.le)

/-- **An embedding that maps the generators into `N`** maps `k(S)` into `N`. -/
theorem fieldRange_le_of_adjoin {S : Set Ω} (σ : adjoin k S →ₐ[k] Ω) (N : IntermediateField k Ω)
    (hS : ∀ s (hs : s ∈ S), σ ⟨s, subset_adjoin k S hs⟩ ∈ N) : σ.fieldRange ≤ N := by
  rintro _ ⟨⟨b, hb⟩, rfl⟩
  induction hb using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x =>
    change σ (algebraMap k (adjoin k S) x) ∈ N
    rw [AlgHom.commutes]
    exact N.algebraMap_mem x
  | add x y hx hy ihx ihy =>
    change σ (⟨x, hx⟩ + ⟨y, hy⟩) ∈ N
    rw [map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    change σ (⟨x, hx⟩⁻¹) ∈ N
    rw [map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    change σ (⟨x, hx⟩ * ⟨y, hy⟩) ∈ N
    rw [map_mul]
    exact mul_mem ihx ihy

/-- **`N` lies in the closure of `σ(N)`** (Volume 9, Lemma 9.118.8, part 2, of the handbook, the iteration). Let the value group be archimedean, let `σ : N → Ω` be a `k`-embedding with `σ(N) ⊆ N`, and let `w(σ b - b) ≤ w(γ) w(b)` for each `b ∈ N`, with `w(γ) < 1`. Then each `b ∈ N` is a limit of elements of `σ(N)`. Put `b_0 = b` and `b_{j + 1} = b_j - σ(b_j)`. Then `b = σ(b_0 + ⋯ + b_{n - 1}) + b_n` and `w(b_n) ≤ w(γ)^n w(b)`. -/
theorem exists_mem_sub_lt_of_valuation_sub_le (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {N : IntermediateField k Ω} (σ : N →ₐ[k] Ω) (hσN : σ.fieldRange ≤ N) {γ : Ω}
    (hγ1 : W.valuation γ < 1)
    (hest : ∀ b, W.valuation (σ b - b) ≤ W.valuation γ * W.valuation (b : Ω)) :
    ∀ b ∈ N, ∀ z : Ω, z ≠ 0 → ∃ c ∈ σ.fieldRange, W.valuation (b - c) < W.valuation z := by
  intro b hb z hz
  have hseq : ∀ n : ℕ, ∃ c ∈ σ.fieldRange, ∃ r ∈ N, b = c + r ∧
      W.valuation r ≤ W.valuation γ ^ n * W.valuation b := by
    intro n
    induction n with
    | zero => exact ⟨0, zero_mem _, b, hb, by rw [zero_add], by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨c, hc, r, hr, hbr, hle⟩ := ih
      have hσr : σ ⟨r, hr⟩ ∈ N := hσN ⟨⟨r, hr⟩, rfl⟩
      refine ⟨c + σ ⟨r, hr⟩, add_mem hc ⟨⟨r, hr⟩, rfl⟩, r - σ ⟨r, hr⟩, sub_mem hr hσr, ?_, ?_⟩
      · rw [hbr]
        ring
      · rw [← Valuation.map_neg, neg_sub, pow_succ, mul_comm (W.valuation γ ^ n), mul_assoc]
        exact (hest ⟨r, hr⟩).trans (mul_le_mul_of_nonneg_left hle zero_le)
  by_cases hb0 : b = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hb0, sub_zero, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
  have hb0' : W.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
  obtain ⟨n, hn⟩ := harch γ (z / b) hγ1 (div_ne_zero hz hb0)
  obtain ⟨c, hc, r, -, hbr, hle⟩ := hseq n
  refine ⟨c, hc, ?_⟩
  have e : b - c = r := by
    rw [hbr]
    ring
  rw [e]
  rw [map_div₀] at hn
  have h2 : W.valuation γ ^ n * W.valuation b < W.valuation z := by
    have h3 := mul_lt_mul_of_pos_right hn (zero_lt_iff.2 hb0')
    rwa [div_mul_cancel₀ _ hb0'] at h3
  exact hle.trans_lt h2

end T5ValuedShift

end Singularity
