/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5DimThree
import Singularity.Valuation.T5ExchangeBase
import Singularity.Valuation.T5Termination
import Singularity.Valuation.T4HenselianRational
import Singularity.Valuation.T4Perturbation

/-!
# The henselian rationality when one distance is infinite, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678), box A9. It states and proves the case `λ₁ < ∞ = λ₂` of Part T5-HR (handbook, Volume 9, Section 3.60, Question 3.60.46). It proves the case `λ₂ < ∞ = λ₁` in the same way. This is Corollary 9.51.3 and Theorem 9.51.2, parts 2 and 3, of the handbook (Volume 9, Section 9.51). The proofs use one deep result of the handbook that is not in Lean as a hypothesis: the closure coordinate of Theorem 9.51.2, part 2 (`ClosureCoordinate`).

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of Definition 9.1.1 for a valuation `V` of `F = k(x, t₁, t₂)` of rank one (`Singularity.T5DimThree.IsImmediateSecondLevel`), and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` that extends `V`. Let `N₂` be the henselization of `F` in `Ω`. The statement `Singularity.T5Assembly.HenselianRationalSecondLevel p` of Part T5-HR asks for `λ₂ < ∞`. So it does not contain the case `λ₁ < ∞ = λ₂`. The module doc of `Singularity.T5Assembly` gives the case `λ₂ = ∞` to Target T4. Target T4 gives a `p`-basis `B` of `F` with `F ⊆ h(k(B))`, but it does not keep `x` in `B`, and it says nothing about a finite immediate extension `L` of `N₂`. Question 3.60.46 asks for each such `L`. This file gives `L = h(k(x, t₁', t₂'))` with `t₁', t₂' ∈ L`.

## The proof

The proof is the proof of Theorem 9.51.2 and Corollary 9.51.3 of the handbook (Theorem 3.2.1 and Corollary 3.2.2 of the T5 research note on H-f, with the repairs R1 to R3 of its referee report).

1. **Step 0, the condition (HF).** In the case `λ₁ < ∞ = λ₂`, the element `t₂` is in the closure of `k(x, t₁)` (`Singularity.T5ExchangeOfLevels.adjoin_insert_le_limits`). So `k(x, u)` is dense in `F` with `u = t₁`, and `u` has a finite distance from `k(x)`. In the case `λ₂ < ∞ = λ₁`, the same holds with `u = t₂` (`Singularity.T5DimThree.isCompleteOverFirstLevel_of_not_hasFiniteDistance`). In both cases `m ≥ 2` (Theorem 9.2.4, part 1, `Singularity.T5DimThree.not_hasFiniteDistance_first` and `Singularity.T5DimThree.not_hasFiniteDistance_second`).
2. **Steps 1 to 3, the closure coordinate.** There is `v ∈ L` such that `L` is in the closure of `k(x, v)`: for each `a ∈ L` and each `y ≠ 0` there is `c ∈ k(x, v)` with `w(a - c) < w(y)`. This is Theorem 9.51.2, part 2. Its proof transfers Section 9.10 of the handbook to the completion of `L` (Proposition 9.51.1, Proposition 9.10.8, part 3, Lemma 9.10.2 and Theorem 4.1.2). It is not in Lean. The file states it as the hypothesis `ClosureCoordinate p`.
3. **Step 4, the field `K`.** Let `L = N₂(s₁, ..., sₙ)`, and let `K = k(x, t₁, t₂, v, s₁, ..., sₙ)` in `Ω`. The field `L` is finite over the henselian field `N₂`, so it is henselian. The henselization of `K` contains `N₂` and each `sᵢ`, so it contains `L`. So `L` is the henselization of `K`. The field `K` is a function field of transcendence degree `m + 2` with a valuation of rank one, it is immediate over `k(x)`, and `k(x, v)` is dense in `K`. These are the data of Target T4 for `(x, v)` in `K`.
4. **Theorem 3.57.5, part 3, in `K` (Theorem 9.51.2, part 3).** There is `z ∉ K^p(x)` with `k(x, z)` dense in `K` (`Singularity.T4PBasis.exists_dense_not_mem_adjoin` with `Singularity.T4Perturbation.perturbationInClosure_holds`). The family `(x, z)` is a part of a `p`-basis `B` of `K` with `m + 2` elements. So `B = (x, z, s)` for one `s ∈ K`. The field `K` is separable over `k(B)` and `k(B)` is dense in `K`. So `K ⊆ h(k(x, z, s))` (`Singularity.mem_henselization_of_isSeparable`), and `L = h(k(x, z, s))`.

## Main definitions

* `ClosureCoordinate`: the closure coordinate of Theorem 9.51.2, part 2, of the handbook (Theorem 3.2.1, part 2, of the research note). This is a named statement, not an axiom.
* `HenselianRationalLambdaTwoInfinite`: Part T5-HR in the case `λ₁ < ∞ = λ₂` (box A9, Question 3.60.46).
* `HenselianRationalLambdaOneInfinite`: Part T5-HR in the case `λ₂ < ∞ = λ₁`.

## Main results

* `pos_of_isImmediateSecondLevel`: `m > 0` for the data of Definition 9.1.1.
* `exists_isHenselizationIn_of_dense`: Step 4. If `L` is in the closure of `k(x, v)` for one `v ∈ L`, then `L = h(k(x, t₁', t₂'))`.
* `henselianRationalLambdaTwoInfinite_of_closureCoordinate`: box A9 from `ClosureCoordinate p`.
* `henselianRationalLambdaOneInfinite_of_closureCoordinate`: the case `λ₂ < ∞ = λ₁` from `ClosureCoordinate p`.

## What is not proved

* `ClosureCoordinate p` is not proved. It needs Section 9.10 of the handbook (Lemma 9.10.2, Proposition 9.10.8 and the transfer of Proposition 9.51.1, repair R1 of the referee report), Proposition 9.8.6 and Theorem 4.1.2. Section 9.10 has had no outside reading.
* Theorem 3.4.2 of the research note (Theorem 9.51.5 of the handbook: for `τ = 1`, HR4 and SA4-good give A4) is not proved here. It needs Proposition H8.12, Lemma H8.2 and Lemma 9.6.5, and the invariant `τ`. They are not in Lean.

## References

* Volume 9, Section 3.60 of the handbook (Question 3.60.46, Proposition 3.60.17, Example 3.60.15).
* Volume 9, Section 9.51 of the handbook (Proposition 9.51.1, Theorem 9.51.2, Corollary 9.51.3).
* Volume 9, Section 3.57 of the handbook (Theorem 3.57.5, Lemmas 3.57.3 and 3.57.4).
* Part 9, Section 9.10 of the handbook (Lemma 9.10.2, Proposition 9.10.8), Proposition 9.8.6 and Theorem 9.2.4.
* The T5 research note on H-f, Theorem 3.2.1 and Corollary 3.2.2, and its referee report (repairs R1 to R3).
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5LambdaTwoInfinite

open T1DescentAssembly T5DimThree

/-! ### The statements -/

/-- **The closure coordinate** (Theorem 9.51.2, part 2, of the handbook, Volume 9, Section 9.51, for Question 3.60.46 of Section 3.60; Theorem 3.2.1, part 2, of the T5 research note on H-f). Let `(x, t₁, t₂)` be the data of Definition 9.1.1 with `m ≥ 2`. Let `u ∈ F` be transcendental over `K₀ = k(x)`, with a finite distance from `K₀`, and let `k(x, u)` be dense in `F`. This is the condition (HF) of the note: the completion of `F` is the closure `L_u` of `K₀(u)`, and `u` is not in the closure of `K₀^ac` (Proposition 9.8.6). Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there is `v ∈ L` such that `L` is in the closure of `k(x, v)`: for each `a ∈ L` and each `y ≠ 0` there is `c ∈ k(x, v)` with `w(a - c) < w(y)`.

The proof uses Section 9.10 of the handbook, transferred from the completion of `F` to the completion of `L` by Proposition 9.51.1 (Steps 1 and 2, with repair R1 of the referee report): Proposition 9.10.8, part 3, gives `v'` in the completion of `L` whose closure `L_{v'}` is the completion of `L`. Lemma 9.10.2 moves `v'` to an element `v` of `L` (Step 3). Theorem 4.1.2 and Proposition 9.8.6 enter through Lemma 9.10.7. By repair R3 the statement does not depend on the field in which the closure is taken: it says that the distance of each `a ∈ L` from `k(x, v)` is infinite.

This is a definition of a proposition, not an axiom. It is not proved in Lean. Section 9.10 has had no outside reading. -/
def ClosureCoordinate (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ u : F), IsImmediateSecondLevel k V x t₁ t₂ → 2 ≤ m →
        Transcendental (adjoin k (Set.range x)) u →
        HasFiniteDistance V (adjoin k (Set.range x)) u →
        DenseSubfield V.valuation (adjoin k (insert u (Set.range x))).toSubfield →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ v ∈ L, ∀ a ∈ L, ∀ y : Ω, y ≠ 0 →
              ∃ c ∈ adjoin k (insert v (Set.range (algebraMap F Ω ∘ x))),
                W.valuation (a - c) < W.valuation y

/-- **Part T5-HR in the case `λ₁ < ∞ = λ₂`** (box A9 of issue #678, handbook Question 3.60.46, Volume 9, Section 3.60). This is the statement `Singularity.T5Assembly.HenselianRationalSecondLevel p` with the hypothesis `λ₂ < ∞` replaced by `λ₁ < ∞ = λ₂`. Let `(x, t₁, t₂)` be the data of Definition 9.1.1, let the distance `λ₁` of `t₁` from `k(x)` be finite, and let the distance `λ₂` of `t₂` from `k(x, t₁)` be infinite. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`. -/
def HenselianRationalLambdaTwoInfinite (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsImmediateSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        ¬ HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **Part T5-HR in the case `λ₂ < ∞ = λ₁`** (handbook Question 3.60.46 and Lemma 3.60.16, Volume 9, Section 3.60). This is the statement `Singularity.T5Assembly.HenselianRationalSecondLevel p` for the data with `λ₁ = ∞`. Let `(x, t₁, t₂)` be the data of Definition 9.1.1, let the distance `λ₁` of `t₁` from `k(x)` be infinite, and let the distance `λ₂` of `t₂` from `k(x, t₁)` be finite. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`. -/
def HenselianRationalLambdaOneInfinite (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsImmediateSecondLevel k V x t₁ t₂ →
        ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-! ### The number of monomials -/

section Data

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The number of monomials is positive.** The data of Definition 9.1.1 and `ringKrullDim V = 1` give `m > 0`. For `m = 0` each nonzero element of `F` has the value of an element of `k`, so the value 1, and `V = F` has Krull dimension 0. -/
theorem pos_of_isImmediateSecondLevel (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (h : IsImmediateSecondLevel k V x t₁ t₂) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    have h1 : ∀ z : F, z ≠ 0 → V.valuation z = 1 := by
      intro z hz
      obtain ⟨c, hc, hzc⟩ :=
        (T5ExchangeBase.isImmediateOver_trans h.2.1 h.2.2.2.1).1 z IntermediateField.mem_top
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero, Valuation.zero_iff] at hzc
        exact hz hzc
      obtain ⟨n, hn⟩ := T5Bridge.IsValueIndependent.exists_valuation_eq hk h.1 hc hc0
      rw [hzc, hn]
      simp
    have hfield : IsField V := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
      have ha' : (a : F) ≠ 0 := fun h0 => ha (Subtype.ext h0)
      refine ⟨⟨(a : F)⁻¹, (V.valuation_le_one_iff _).1 (h1 _ (inv_ne_zero ha')).le⟩, ?_⟩
      apply Subtype.ext
      show (a : F) * (a : F)⁻¹ = 1
      exact mul_inv_cancel₀ ha'
    have h0 := ringKrullDim_eq_zero_of_isField hfield
    rw [hV] at h0
    exact one_ne_zero h0
  · exact hm

/-- **`m ≥ 2` when `λ₁ < ∞`** (Theorem 9.2.4, part 1). For `m = 1` the distance `λ₁` is infinite. -/
theorem two_le_of_hasFiniteDistance_first (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (h : IsImmediateSecondLevel k V x t₁ t₂)
    (hfin : HasFiniteDistance V (adjoin k (Set.range x)) t₁) : 2 ≤ m := by
  have hm := pos_of_isImmediateSecondLevel hk hV h
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | h2
  · exact absurd hfin (not_hasFiniteDistance_first hk hV h)
  · exact h2

/-- **`m ≥ 2` when `λ₂ < ∞`** (Theorem 9.2.4, part 1). For `m = 1` the distance `λ₂` is infinite. -/
theorem two_le_of_hasFiniteDistance_second (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (h : IsImmediateSecondLevel k V x t₁ t₂)
    (hfin : HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂) : 2 ≤ m := by
  have hm := pos_of_isImmediateSecondLevel hk hV h
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | h2
  · exact absurd hfin (not_hasFiniteDistance_second hk h)
  · exact h2

end Data

/-! ### Step 4: the henselization of `k(x, z, s)` -/

section Step

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **Step 4 of the proof of Theorem 9.51.2 of the handbook** (Volume 9, Section 9.51, for Question 3.60.46 of Section 3.60, with Theorem 3.57.5, part 3; Theorem 3.2.1 of the research note). Let `(x, t₁, t₂)` be the data of Definition 9.1.1, let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`, and let `v ∈ L` be such that `L` is in the closure of `k(x, v)`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`.

Let `L = N₂(s₁, ..., sₙ)` and `K = k(x, t₁, t₂, v, s₁, ..., sₙ)`. Then `L` is the henselization of `K`, and the data of Target T4 hold for `(x, v)` in `K`. A `p`-basis `(x, z, s)` of `K` with `k(x, z)` dense in `K` gives `K ⊆ h(k(x, z, s))`, so `L = h(k(x, z, s))`. -/
theorem exists_isHenselizationIn_of_dense (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsImmediateSecondLevel k V x t₁ t₂) {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (himm : IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      L)
    {v : Ω} (hvL : v ∈ L)
    (hdense : ∀ a ∈ L, ∀ y : Ω, y ≠ 0 →
      ∃ c ∈ adjoin k (insert v (Set.range (algebraMap F Ω ∘ x))), W.valuation (a - c) < W.valuation y) :
    ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L := by
  classical
  have := Fact.mk hp
  have hm := pos_of_isImmediateSecondLevel hk hV hd
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  set ιF := (IsScalarTower.toAlgHom k F Ω).fieldRange with hιF
  set N := henselization W.valuation ιF with hN
  have hιFN : ιF ≤ N := (isHenselizationIn_henselization W.valuation ιF).le
  have hFL : ∀ a : F, algebraMap F Ω a ∈ L := fun a =>
    hle (hιFN (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩))
  -- The field `L` is henselian.
  have hLh : IsHenselianIn W.valuation L := by
    have : Algebra.IsAlgebraic N (extendScalars hle) := Algebra.IsAlgebraic.of_finite _ _
    exact isHenselianIn_restrictScalars_of_isAlgebraic W.valuation
      (isHenselizationIn_henselization W.valuation ιF).isHenselianIn (extendScalars hle)
  -- Generators of `L` over `N₂`.
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := N) (M := extendScalars hle)
  -- The field `K`.
  set S : Set Ω := insert v (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁)
    (Set.range (algebraMap F Ω ∘ x)))) ∪ Set.range (fun i => (s i : Ω)) with hS
  set K := adjoin k S with hK
  have hSL : S ⊆ L := by
    rintro z ((rfl | rfl | rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hvL
    · exact hFL t₂
    · exact hFL t₁
    · exact hFL (x i)
    · exact (s i).2
  have hKL : K ≤ L := adjoin_le_iff.2 hSL
  have hιFK : ιF ≤ K := by
    intro z hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have ha : a ∈ adjoin k (insert t₂ (insert t₁ (Set.range x))) := hd.2.2.2.2.2 ▸ mem_top
    have hmap : (adjoin k (insert t₂ (insert t₁ (Set.range x)))).map
        (IsScalarTower.toAlgHom k F Ω) ≤ K := by
      rw [adjoin_map, adjoin_le_iff]
      rintro _ ⟨b, hb, rfl⟩
      apply subset_adjoin
      rcases hb with rfl | rfl | ⟨i, rfl⟩
      · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    exact hmap ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
  -- The field `L` is the henselization of `K`.
  have hNK : N ≤ henselization W.valuation K := T5Termination.henselization_mono hιFK
  have hLK : L ≤ henselization W.valuation K := by
    intro z hz
    suffices h : ∀ a : extendScalars hle, a ∈ Submodule.span N (Set.range s) →
        (a : Ω) ∈ henselization W.valuation K from
      h ⟨z, hz⟩ (hs ▸ Submodule.mem_top)
    intro a ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact (isHenselizationIn_henselization W.valuation K).le
        (subset_adjoin k S (Or.inr ⟨i, rfl⟩))
    | zero => exact (henselization W.valuation K).zero_mem
    | add b c _ _ hb hc => exact (henselization W.valuation K).add_mem hb hc
    | smul c b _ hb =>
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact (henselization W.valuation K).mul_mem (hNK c.2) hb
  have hKLh : IsHenselizationIn W.valuation K L :=
    ⟨hKL, hLh, fun E hE hKE => hLK.trans
      ((isHenselizationIn_henselization W.valuation K).le_of_isHenselianIn E hE hKE)⟩
  -- The elements of `K`.
  have hXK : ∀ i, algebraMap F Ω (x i) ∈ K := fun i => subset_adjoin k S
    (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))))
  have hvK : v ∈ K := subset_adjoin k S (Or.inl (Set.mem_insert _ _))
  have ht₁K : algebraMap F Ω t₁ ∈ K := hιFK (AlgHom.mem_fieldRange.2 ⟨t₁, rfl⟩)
  have ht₂K : algebraMap F Ω t₂ ∈ K := hιFK (AlgHom.mem_fieldRange.2 ⟨t₂, rfl⟩)
  let xK : Fin m → K := fun i => ⟨algebraMap F Ω (x i), hXK i⟩
  let vK : K := ⟨v, hvK⟩
  let t₁K : K := ⟨algebraMap F Ω t₁, ht₁K⟩
  let t₂K : K := ⟨algebraMap F Ω t₂, ht₂K⟩
  -- The field `k` is in `W ∩ K`.
  have hkK : ∀ a : k, algebraMap k K a ∈ W.comap (algebraMap K Ω) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k F Ω]
    have h := hk a
    rw [← hW] at h
    exact h
  -- The values of `x`.
  have hXW : IsValueIndependent W (algebraMap F Ω ∘ x) :=
    T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hd.1
  have hxK : IsValueIndependent (W.comap (algebraMap K Ω)) xK :=
    T5ExchangeBase.isValueIndependent_of_comp (f := K.val) (x := xK) rfl hXW
  -- The rank one.
  have hVK : ringKrullDim (W.comap (algebraMap K Ω)) = 1 := by
    have hne := T5ExchangeBase.valuation_ne_one hXW ⟨0, hm⟩
    have h0 : algebraMap F Ω (x ⟨0, hm⟩) ≠ 0 := hXW.1 ⟨0, hm⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact T5ExchangeBase.ringKrullDim_comap_eq_one W K harch (hXK _) h0 hlt
    · refine T5ExchangeBase.ringKrullDim_comap_eq_one W K harch (inv_mem (hXK ⟨0, hm⟩))
        (inv_ne_zero h0) ?_
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
  -- The field `K` is a function field.
  have hSfin : S.Finite :=
    ((((Set.finite_range _).insert _).insert _).insert _).union (Set.finite_range _)
  have hFFK : IsFunctionField k K := by
    have hsub : S ⊆ Set.range (Subtype.val : K → Ω) := fun z hz =>
      ⟨⟨z, subset_adjoin k S hz⟩, rfl⟩
    have htop : adjoin k (Subtype.val ⁻¹' S : Set K) = ⊤ := by
      apply IntermediateField.lift_injective K
      rw [lift_adjoin, lift_top, Set.image_preimage_eq_of_subset hsub]
    refine ⟨(hSfin.preimage Subtype.val_injective.injOn).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, htop]
  -- The transcendence degree of `K`.
  have hT : AlgebraicIndependent k fun o : Option (Option (Fin m)) =>
      o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
    have h := (T5DimThree.algebraicIndependent hk hd).map' (f := IsScalarTower.toAlgHom k F Ω)
      (fun a b hab => (algebraMap F Ω).injective hab)
    have heq : ((IsScalarTower.toAlgHom k F Ω) ∘
        fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) =
        fun o : Option (Option (Fin m)) =>
          o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
      funext o
      rcases o with _ | (_ | i) <;> rfl
    rw [heq] at h
    exact h
  have hAIK : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim t₂K fun o' => o'.elim t₁K xK := by
    refine AlgebraicIndependent.of_comp K.val ?_
    have heq : (K.val ∘ fun o : Option (Option (Fin m)) => o.elim t₂K fun o' => o'.elim t₁K xK) =
        fun o : Option (Option (Fin m)) =>
          o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
      funext o
      rcases o with _ | (_ | i) <;> rfl
    rw [heq]
    exact hT
  have htrΩ : Algebra.trdeg k Ω = (m + 2 : ℕ) := by
    rw [← trdeg_add_eq k F (A := Ω), trdeg_eq_zero (R := F) (A := Ω), add_zero]
    exact T5DimThree.trdeg_eq hk hd
  have htrK : Algebra.trdeg k K = (m + 2 : ℕ) := by
    refine le_antisymm ?_ ?_
    · rw [← htrΩ]
      exact trdeg_le_of_injective K.val Subtype.val_injective
    · have h1 := hAIK.lift_cardinalMk_le_trdeg
      simp only [Cardinal.lift_uzero, Cardinal.mk_option, Cardinal.mk_fin, Cardinal.lift_add,
        Cardinal.lift_natCast, Cardinal.lift_one] at h1
      refine le_of_eq_of_le ?_ h1
      push_cast
      ring
  -- The immediacy of `K` over `k(x)`.
  have hFimm : IsImmediateOver V (adjoin k (Set.range x)) ⊤ :=
    T5ExchangeBase.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  have hΩimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) ιF := by
    have h := (T4ClosureForm.isImmediateOver_map_iff (VB := W)
      (f := IsScalarTower.toAlgHom k F Ω) hW _ _).2 hFimm
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map] at h
    exact h
  have hNimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) N :=
    T5ExchangeBase.isImmediateOver_of_forall_approx hΩimm fun z hz y hy =>
      exists_valuation_sub_lt_of_mem_henselization W harch ιF hz hy
  have hLimm := T5ExchangeBase.isImmediateOver_trans hNimm himm
  have himmΩK : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) K :=
    ⟨fun z hz => hLimm.1 z (hKL hz), fun z hz h1 => hLimm.2 z (hKL hz) h1⟩
  have himmK : IsImmediateOver (W.comap (algebraMap K Ω)) (adjoin k (Set.range xK)) ⊤ := by
    refine (T4ClosureForm.isImmediateOver_map_iff (VB := W) (f := K.val) rfl _ _).1 ?_
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact himmΩK
  -- The field `k(x, v)` is dense in `K`.
  have hdenseK : DenseSubfield (W.comap (algebraMap K Ω)).valuation
      (adjoin k (insert vK (Set.range xK))).toSubfield := by
    intro z y hy
    obtain ⟨c, hc, hlt⟩ := hdense z (hKL z.2) y (fun h => hy (Subtype.ext h))
    have hc' : c ∈ (adjoin k (insert vK (Set.range xK))).map K.val := by
      rw [T4ClosureForm.map_adjoin_insert]
      exact hc
    obtain ⟨c', hc'K, rfl⟩ := (IntermediateField.mem_map _).1 hc'
    refine ⟨c', hc'K, ?_⟩
    rw [valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap K Ω) rfl, map_sub]
    exact hlt
  have hT4 : IsCompleteOverFirstLevel k (W.comap (algebraMap K Ω)) xK vK :=
    ⟨hxK, ⟨fun z _ => himmK.1 z mem_top, fun z _ hz => himmK.2 z mem_top hz⟩, hdenseK⟩
  -- Theorem 3.57.5, part 3, in `K`.
  let _ : Algebra k (W.comap (algebraMap K Ω)) :=
    ((algebraMap k K).codRestrict (W.comap (algebraMap K Ω)).toSubring hkK).toAlgebra
  have _ : IsScalarTower k (W.comap (algebraMap K Ω)) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hFFK
  obtain ⟨z, hzA, hdz⟩ := T4PBasis.exists_dense_not_mem_adjoin (p := p) hT4 hVK hm
    (by norm_num : 1 ≤ 2) htrK
    (T4Perturbation.perturbationInClosure_holds p hp k K hFFK _ hkK hVK m xK vK hT4)
  -- The `p`-basis `(x, z, s)` of `K`.
  set X₀ := Finset.univ.image xK with hX₀
  have hxinj : Function.Injective xK :=
    (T5Bridge.IsValueIndependent.algebraicIndependent hkK hxK).injective
  have hzX : z ∉ X₀ := fun h => hzA (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
  have hXind := T4PBasis.isPIndependent_image (p := p) hT4
  have hzXind : Singularity.Algebra.IsPIndependent k p (insert z X₀) := by
    rw [Singularity.Algebra.isPIndependent_iff_finrank] at hXind ⊢
    rw [Singularity.Algebra.finrank_adjoin_insert hzA, hXind, Finset.card_insert_of_notMem hzX,
      pow_succ']
  obtain ⟨B, hsub, hB, hcard⟩ :=
    T1PBasisExists.exists_isPBasis_superset_of_perfectField (k := k) htrK hzXind
  have hcardX : (insert z X₀).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hzX, hX₀, Finset.card_image_of_injective _ hxinj,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, B \ insert z X₀ = {s₀} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hcardX]
    omega)
  have hBeq : B = insert s₀ (insert z X₀) := by
    rw [← Finset.sdiff_union_of_subset hsub, hs₀, ← Finset.insert_eq]
  have hcoe : ((insert z X₀ : Finset K) : Set K) = insert z (Set.range xK) := by
    simp [X₀]
  have hzB : insert z (Set.range xK) ⊆ (B : Set K) := hcoe ▸ Finset.coe_subset.mpr hsub
  -- The field `K` is in the henselization of `k(x, z, s)`.
  set K₀ := adjoin k (B : Set K)
  have hK₀ : DenseSubfield (W.comap (algebraMap K Ω)).valuation K₀.toSubfield :=
    hdz.of_le fun _ hc => adjoin_le_iff.mpr (hzB.trans (subset_adjoin _ _)) hc
  have hsep : Algebra.IsSeparable K₀ K := T1PBasisExists.isSeparable_adjoin_of_isPBasis hB
  have hE : adjoin k (algebraMap K Ω '' (B : Set K)) = K₀.map (IsScalarTower.toAlgHom k K Ω) := by
    rw [adjoin_map, IsScalarTower.coe_toAlgHom']
  set E := adjoin k (algebraMap K Ω '' (B : Set K))
  have hmemE : ∀ b ∈ K₀, algebraMap K Ω b ∈ E := fun b hb => by
    rw [hE]
    exact ⟨b, hb, rfl⟩
  have hKE : K ≤ henselization W.valuation E := by
    intro a' ha'
    obtain ⟨a, rfl⟩ : ∃ a : K, algebraMap K Ω a = a' := ⟨⟨a', ha'⟩, rfl⟩
    let ψ : K₀ →+* E :=
      ((algebraMap K Ω).comp (algebraMap K₀ K)).codRestrict E fun b => hmemE b b.2
    have hroot : aeval (algebraMap K Ω a) ((minpoly K₀ a).map ψ) = 0 := by
      have hψ : (algebraMap E Ω).comp ψ = (algebraMap K Ω).comp (algebraMap K₀ K) :=
        RingHom.ext fun _ => rfl
      rw [aeval_def, eval₂_map, hψ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
    have hsepa : IsSeparable E (algebraMap K Ω a) :=
      Polynomial.Separable.of_dvd (Polynomial.Separable.map (f := ψ)
        (Algebra.IsSeparable.isSeparable K₀ a)) (minpoly.dvd E _ hroot)
    refine mem_henselization_of_isSeparable W E hsepa fun c hc hc0 => ?_
    rw [hE] at hc
    obtain ⟨b, -, rfl⟩ := hc
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hc0 (map_zero _)
    obtain ⟨e, he, hlt⟩ := hK₀ a b hb0
    refine ⟨algebraMap K Ω e, hmemE e he, ?_⟩
    rw [← map_sub]
    exact (valuation_lt_iff_of_comap_eq rfl _ _).mp hlt
  have hBimg : algebraMap K Ω '' (B : Set K) =
      insert (s₀ : Ω) (insert (z : Ω) (Set.range (algebraMap F Ω ∘ x))) := by
    rw [hBeq, Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq, hX₀,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  -- The conclusion.
  refine ⟨(z : Ω), hKL z.2, (s₀ : Ω), hKL s₀.2, ?_⟩
  refine T5Termination.isHenselizationIn_of_le hKLh ?_ ?_
  · rw [adjoin_le_iff]
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact hKL s₀.2
    · exact hKL z.2
    · exact hKL (hXK i)
  · rw [← hBimg]
    exact hKE

end Step

/-! ### The two cases -/

variable {p : ℕ}

/-- **Box A9: Part T5-HR in the case `λ₁ < ∞ = λ₂`** (handbook Question 3.60.46, Volume 9, Section 3.60, and Corollary 9.51.3, Section 9.51; Theorem 3.2.1, case (i), and Corollary 3.2.2 of the T5 research note on H-f). The closure coordinate `ClosureCoordinate p` gives `HenselianRationalLambdaTwoInfinite p`. The distance of `t₂` from `k(x, t₁)` is infinite, so `t₂` is in the closure of `k(x, t₁)`, and `k(x, t₁)` is dense in `F`. The distance `λ₁` is finite, so `m ≥ 2`. The closure coordinate with `u = t₁` gives `v ∈ L` with `L` in the closure of `k(x, v)`, and Step 4 (`exists_isHenselizationIn_of_dense`) gives `L = h(k(x, t₁', t₂'))`. -/
theorem henselianRationalLambdaTwoInfinite_of_closureCoordinate (h : ClosureCoordinate.{u} p) :
    HenselianRationalLambdaTwoInfinite.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hfin hinf L hle hfinL himm
  have h2 := two_le_of_hasFiniteDistance_first hk hV hd hfin
  have hdense : DenseSubfield V.valuation (adjoin k (insert t₁ (Set.range x))).toSubfield := by
    have hcl := T5ExchangeOfLevels.adjoin_insert_le_limits hinf
    rw [hd.2.2.2.2.2] at hcl
    intro z y hy
    obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1 (hcl (mem_top (x := z)))
      (V.valuation y) ((Valuation.ne_zero_iff _).2 hy)
    exact ⟨c, hc, hlt⟩
  obtain ⟨v, hvL, hv⟩ :=
    h hp k F Ω V W hW hk hV m x t₁ t₂ t₁ hd h2 hd.2.2.1 hfin hdense L hle hfinL himm
  exact exists_isHenselizationIn_of_dense hp hW hk hV hd hle hfinL himm hvL hv

/-- **Part T5-HR in the case `λ₂ < ∞ = λ₁`** (handbook Question 3.60.46 and Lemma 3.60.16, Volume 9, Section 3.60, and Theorem 9.51.2, case (ii), Section 9.51; Theorem 3.2.1, case (ii), of the T5 research note on H-f). The closure coordinate `ClosureCoordinate p` gives `HenselianRationalLambdaOneInfinite p`. The distance `λ₁` is infinite, so `k(x, t₂)` is dense in `F` (`Singularity.T5DimThree.isCompleteOverFirstLevel_of_not_hasFiniteDistance`). The distance of `t₂` from `k(x)` is at most `λ₂ < ∞`, and `m ≥ 2`. The closure coordinate with `u = t₂` and Step 4 (`exists_isHenselizationIn_of_dense`) give `L = h(k(x, t₁', t₂'))`. -/
theorem henselianRationalLambdaOneInfinite_of_closureCoordinate (h : ClosureCoordinate.{u} p) :
    HenselianRationalLambdaOneInfinite.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hinf hfin L hle hfinL himm
  have h2 := two_le_of_hasFiniteDistance_second hk hV hd hfin
  have hT := isCompleteOverFirstLevel_of_not_hasFiniteDistance hd hinf
  have hsub : adjoin k (Set.range x) ≤ adjoin k (insert t₁ (Set.range x)) :=
    adjoin.mono k _ _ (Set.subset_insert _ _)
  have hfin' : HasFiniteDistance V (adjoin k (Set.range x)) t₂ := by
    obtain ⟨y, hy0, hy⟩ := hfin
    exact ⟨y, hy0, fun c hc => hy c (hsub hc)⟩
  have htr : Transcendental (adjoin k (Set.range x)) t₂ := by
    have h' := hd.2.2.2.2.1
    rw [IntermediateField.transcendental_adjoin_iff] at h' ⊢
    exact Transcendental.of_tower_top_of_subalgebra_le
      (Algebra.adjoin_mono (Set.subset_insert _ _)) h'
  obtain ⟨v, hvL, hv⟩ :=
    h hp k F Ω V W hW hk hV m x t₁ t₂ t₂ hd h2 htr hfin' hT.2.2 L hle hfinL himm
  exact exists_isHenselizationIn_of_dense hp hW hk hV hd hle hfinL himm hvL hv

end T5LambdaTwoInfinite

end Singularity
