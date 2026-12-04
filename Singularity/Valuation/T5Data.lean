/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Isoclinic
import Singularity.Valuation.T5SettingSMain
import Singularity.Valuation.T5Bridge
import Singularity.Valuation.T4RationalField
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The data of Target T5 and the field `F`

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It formalizes Definition 9.1.1 (the data of Target T5) and Lemma 9.1.2, parts 1 and 2, of Volume 9 of the handbook. Then it uses them to remove the hypothesis of `Singularity.T5Isoclinic.IsIsoclinicTower.length_lt` in the data of Target T5, with the `p`-order of the paragraph before Theorem 9.5.32 of the handbook.

All fields are intermediate fields of a field `Ω` with a valuation subring `W`, as in `Singularity/Valuation/T5SettingS.lean` and `Singularity/Valuation/T5Isoclinic.lean`. The values are in multiplicative notation. So the additive value `ν(z)` of the handbook is `ev (W.valuation z)` for a real weight `ev`, a larger additive value is a smaller multiplicative value, and the additive value `q ν(z)` is `W.valuation z ^ q`. A Laurent monomial `x ^ n = ∏ i, x i ^ n i` with `n ∈ ℤ ^ m` is `Singularity.laurentMonomial x n`. Its value is the value `∑ i, n i ν(x i)` of the handbook.

1. **The data** (`T5Data`, Definition 9.1.1). The valuation is trivial on `k`. It has real values (`IsRealValued`), in the form of the real weights `ev` of `Singularity/Valuation/T5SecondLevelType.lean`. It is not trivial on `F`, so it has rank one. The values of `x` are independent (`Singularity.IsValueIndependent`). The element `t₁` is transcendental over `K₀ = k(x)` (`baseField`), and `E = k(x, t₁)` (`firstField`) is immediate over `K₀` (`Singularity.IsImmediateOver`). The element `t₂` is transcendental over `E`, and `F = k(x, t₁, t₂)` (`secondField`) is immediate over `E`.
2. **The field `K₀`** (Lemma 9.1.2, part 1). Distinct Laurent monomials have distinct values (`T5Data.eq_of_valuation_eq`). The value of a polynomial in `x` is the value of its dominant monomial, that is the least value of a term in additive notation (`T5Data.exists_valuation_aeval_eq`). So `x` is algebraically independent over `k` (`T5Data.algebraicIndependent`). Each value of `K₀ˣ` is the value of a Laurent monomial (`T5Data.exists_valuation_eq_of_mem_baseField`), and the residue field of `K₀` is `k` (`T5Data.exists_valuation_sub_lt_of_mem_baseField`). These are the results of box B5 in `Singularity/Valuation/T5Bridge.lean`, stated for the data.
3. **The field `F` and its henselization** (Lemma 9.1.2, part 2). The field `F` is immediate over `K₀` (`T5Data.isImmediateOver_secondField`). The real values make the value group archimedean (`IsRealValued.exists_pow_lt`), so the henselization `F^h` of `F` in `Ω` is immediate over `K₀` too, for `Ω` algebraically closed (`T5Data.isImmediateOver_henselization`). For each field `L` that is immediate over `K₀`, each value of `Lˣ` is the value of exactly one Laurent monomial (`T5Data.existsUnique_valuation_eq_of_isImmediateOver`), and the residue field of `L` is `k` (`T5Data.exists_valuation_sub_lt_of_isImmediateOver`). If `K₀ ≤ L`, then the value group of `L` is `ℤ ^ m` (`T5Data.valueEquiv`, from `Singularity.T4RationalField.valueEquiv`), and its rational rank is `m` (`T5Data.rationalRank_eq`). The data give `m ≥ 1` (`T5Data.pos`, Lemma 9.1.3), and `W` has Krull dimension `1` (`T5Data.ringKrullDim_eq_one`).
4. **The `p`-order** (Section 9.5 of the handbook, before Theorem 9.5.32). Let all nonzero elements of a field `M` have the values of Laurent monomials (`HasMonomialValues`). If `W.valuation z ^ (p ^ N)` is the value of `x ^ n` for some `z ∈ M`, then `p ^ N` divides each `n i` (`HasMonomialValues.pow_dvd_of_valuation_pow_eq`). So for `n i ≠ 0` and `N > ord_p(n i)` the value of `x ^ n` is not a `p ^ N`-th power of a value of `M` (`HasMonomialValues.valuation_pow_ne_of_padicValInt_lt`), and each value `≠ 1` of `Mˣ` is not a `p ^ N`-th power for some `N` (`HasMonomialValues.exists_valuation_pow_ne`). A value of `Mˣ` that is a `p ^ j`-th power for each `j` is `1` (`HasMonomialValues.valuation_eq_one_of_forall_pow`). This is condition (V1) of Theorem 9.13.1 for the values of `M`, in the multiplicative form of `W`.
5. **Towers of isoclinic additive moves** (Theorem 9.5.32, part 2). For `M` with monomial values, `IsIsoclinicTower.length_lt` gives `r ≤ ord_p(n i)` and `e 0 + ... + e (r - 1) ≤ ord_p(n i)` for `w (s 0) = w (x ^ n)` and `n i ≠ 0` (`HasMonomialValues.length_le_padicValInt`, `HasMonomialValues.sum_le_padicValInt`), and a bound on `r` that depends only on `s 0` (`HasMonomialValues.exists_length_bound`). In the data of Target T5 these hold for `M = F^h` with no further hypothesis (`T5Data.length_le_padicValInt`, `T5Data.sum_le_padicValInt`, `T5Data.exists_length_bound`, `T5Data.exists_valuation_pow_ne`).

## Main results

* `T5Data`: Definition 9.1.1, the data of Target T5.
* `T5Data.eq_of_valuation_eq`, `T5Data.exists_valuation_aeval_eq`, `T5Data.algebraicIndependent`, `T5Data.exists_valuation_eq_of_mem_baseField` and `T5Data.exists_valuation_sub_lt_of_mem_baseField`: Lemma 9.1.2, part 1.
* `T5Data.isImmediateOver_secondField`, `T5Data.isImmediateOver_henselization`, `T5Data.existsUnique_valuation_eq_of_isImmediateOver`, `T5Data.exists_valuation_sub_lt_of_isImmediateOver`, `T5Data.valueEquiv` and `T5Data.rationalRank_eq`: Lemma 9.1.2, part 2, for `F` and for `F^h`.
* `T5Data.pos`: Lemma 9.1.3. `T5Data.ringKrullDim_eq_one`: the rank one.
* `HasMonomialValues.exists_valuation_pow_ne` and `T5Data.exists_valuation_pow_ne`: the `p`-order of a value `≠ 1` is finite.
* `HasMonomialValues.length_le_padicValInt`, `HasMonomialValues.exists_length_bound`, `T5Data.length_le_padicValInt` and `T5Data.exists_length_bound`: Theorem 9.5.32, part 2, in the data of Target T5, with no extra hypothesis.

## The choices

* The handbook asks that `ν` has real values and rank one. The file asks a real weight `ev` of the value group of `W` (`IsRealValued`), as the theorems of `Singularity/Valuation/T5SecondLevelType.lean` do, and an element of `F` with a value `≠ 1`. In the handbook `Ω` is the completion of `F`, so the values of `Ω` are the values of `F`. The file asks the real weight on all of `Ω`. This holds for the completion and for its algebraic closure.
* The handbook takes `k` algebraically closed of characteristic `p > 0`. The results of this file do not use it, so `k` is a field.
* The handbook writes `ord_p(γ)` for the largest `j` with `γ ∈ p ^ j Γ`. For `γ` the value of `x ^ n` with `n ≠ 0` this is the least `p`-adic valuation `padicValInt p (n i)` with `n i ≠ 0`. The file states the bounds for each `i` with `n i ≠ 0`, and it does not define `ord_p`.
* A field `M` with monomial values is the form of the field `M` of `IsIsoclinicTower.length_lt` that the proof uses. The file proves it for each field that is immediate over `K₀`, in particular for `F` and `F^h`.

## What is not proved

* Lemma 9.1.2, parts 3 and 4, are not stated here. Part 3 is box B1 of `Singularity/Valuation/T5Bridge.lean` in the form of Part T5-R.
* Condition (V1) of `Singularity.T5AdditiveTower.CondV1` is for a normed field. The file proves (V1) for the values of `M` in the multiplicative form of `W` (`HasMonomialValues.valuation_eq_one_of_forall_pow`), and it does not build the norm.
* Theorem 9.5.32, part 4, and Corollary 9.5.33 are not proved here. The file does not show that the moves of the alternating exchange of Section 3.59 are isoclinic additive moves. Box G8 and Target T5 stay open.

## References

* The handbook, Volume 9, Definition 9.1.1, Lemma 9.1.2 and Lemma 9.1.3.
* The handbook, Volume 9, Section 9.5, the paragraph before Theorem 9.5.32, and Theorem 9.5.32, part 2.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open IntermediateField

namespace Singularity

namespace T5Data

open T5Isoclinic

/-! ### The data -/

section Defs

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ}

/-- **The field `K₀ = k(x)`** (Volume 9, Definition 9.1.1, part 2). -/
abbrev baseField (x : Fin m → Ω) : IntermediateField k Ω :=
  adjoin k (Set.range x)

/-- **The field `E = k(x, t₁)`** (Volume 9, Definition 9.1.1, part 3). -/
abbrev firstField (x : Fin m → Ω) (t₁ : Ω) : IntermediateField k Ω :=
  adjoin k (insert t₁ (Set.range x))

/-- **The field `F = k(x, t₁, t₂)`** (Volume 9, Definition 9.1.1, part 4). -/
abbrev secondField (x : Fin m → Ω) (t₁ t₂ : Ω) : IntermediateField k Ω :=
  adjoin k (insert t₂ (insert t₁ (Set.range x)))

variable {k}

/-- **Real values.** There is a real weight `ev` of the value group of `W`: it takes products to sums, and it reverses the strict order on the nonzero values. Then `ev (W.valuation z)` is the additive value `ν(z)` of the handbook. This is the form of the real values in `Singularity/Valuation/T5SecondLevelType.lean`. -/
def IsRealValued (W : ValuationSubring Ω) : Prop :=
  ∃ ev : W.ValueGroup → ℝ, (∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b) ∧
    ∀ a b, a ≠ 0 → a < b → ev b < ev a

variable {x : Fin m → Ω} {t₁ t₂ : Ω}

/-- `K₀ ≤ E`. -/
theorem baseField_le_firstField : baseField k x ≤ firstField k x t₁ :=
  adjoin.mono _ _ _ (Set.subset_insert _ _)

/-- `E ≤ F`. -/
theorem firstField_le_secondField : firstField k x t₁ ≤ secondField k x t₁ t₂ :=
  adjoin.mono _ _ _ (Set.subset_insert _ _)

/-- `K₀ ≤ F`. -/
theorem baseField_le_secondField : baseField k x ≤ secondField k x t₁ t₂ :=
  baseField_le_firstField.trans firstField_le_secondField

end Defs

/-! ### Real values -/

section RealValued

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **Real values are archimedean.** If the values are real, then for each `e` with `w e < 1` and each `y ≠ 0` there is `n` with `w e ^ n < w y`. This is the hypothesis `harch` of `Singularity.exists_valuation_sub_lt_of_mem_henselization`. -/
theorem IsRealValued.exists_pow_lt (h : IsRealValued W) :
    ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y := by
  obtain ⟨ev, hev, hev'⟩ := h
  intro e y he hy
  have hy0 : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  by_cases he0 : W.valuation e = 0
  · exact ⟨1, by rw [he0, pow_one]; exact zero_lt_iff.2 hy0⟩
  have h1 : ev 1 = 0 := by
    have h := hev 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    linarith
  have hpow : ∀ n : ℕ, ev (W.valuation e ^ n) = n * ev (W.valuation e) := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hev _ _ (pow_ne_zero _ he0) he0, ih]
      push_cast
      ring
  have hpos : 0 < ev (W.valuation e) := by
    have h := hev' _ _ he0 he
    rwa [h1] at h
  obtain ⟨n, hn⟩ := exists_nat_gt (ev (W.valuation y) / ev (W.valuation e))
  refine ⟨n, ?_⟩
  have hlt : ev (W.valuation y) < ev (W.valuation e ^ n) := by
    rw [hpow]
    rwa [div_lt_iff₀ hpos] at hn
  rcases lt_trichotomy (W.valuation e ^ n) (W.valuation y) with h | h | h
  · exact h
  · rw [h] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (not_lt.2 (hev' _ _ hy0 h).le)

end RealValued

end T5Data

/-! ### The structure -/

section Structure

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ}

/-- **The data of Target T5** (Volume 9, Definition 9.1.1).

1. The valuation is trivial on `k`, it has real values, and it is not trivial on `F`. So it has rank one on `F`.
2. The values of `x` are linearly independent over `ℚ`.
3. The element `t₁` is transcendental over `K₀ = k(x)`, and `E = k(x, t₁)` is immediate over `K₀`.
4. The element `t₂` is transcendental over `E`, and `F = E(t₂) = k(x, t₁, t₂)` is immediate over `E`. -/
structure T5Data (W : ValuationSubring Ω) (x : Fin m → Ω) (t₁ t₂ : Ω) : Prop where
  /-- The valuation is trivial on `k`: the elements of `k` lie in `W`. -/
  mem : ∀ a : k, algebraMap k Ω a ∈ W
  /-- The values are real numbers. -/
  isRealValued : T5Data.IsRealValued W
  /-- The valuation is not trivial on `F`. -/
  exists_ne_one : ∃ z ∈ T5Data.secondField k x t₁ t₂, z ≠ 0 ∧ W.valuation z ≠ 1
  /-- The values of `x` are linearly independent over `ℚ`. -/
  isValueIndependent : IsValueIndependent W x
  /-- The element `t₁` is transcendental over `K₀`. -/
  transcendental_one : Transcendental (T5Data.baseField k x) t₁
  /-- The field `E` is immediate over `K₀`. -/
  isImmediateOver_one : IsImmediateOver W (T5Data.baseField k x) (T5Data.firstField k x t₁)
  /-- The element `t₂` is transcendental over `E`. -/
  transcendental_two : Transcendental (T5Data.firstField k x t₁) t₂
  /-- The field `F` is immediate over `E`. -/
  isImmediateOver_two :
    IsImmediateOver W (T5Data.firstField k x t₁) (T5Data.secondField k x t₁ t₂)

end Structure

namespace T5Data

open T5Isoclinic

/-! ### Lemma 9.1.2 -/

section Lemma

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → Ω} {t₁ t₂ : Ω}

/-- **Distinct monomials have distinct values** (Volume 9, Lemma 9.1.2, part 1). Two Laurent monomials in `x` with the same value have the same exponent. -/
theorem eq_of_valuation_eq (hD : T5Data k W x t₁ t₂) {a b : Fin m → ℤ}
    (h : W.valuation (laurentMonomial x a) = W.valuation (laurentMonomial x b)) : a = b :=
  T1DominanceAtValue.laurentMonomial_eq_of_valuation_eq hD.isValueIndependent.2
    hD.isValueIndependent.1 h

/-- **The value of a polynomial** (Volume 9, Lemma 9.1.2, part 1). Each polynomial `f ≠ 0` over `k` has a monomial `x ^ d` in its support with the largest value, and `f(x)` has the value of `x ^ d`. In additive notation, the value of `f(x)` is the least value of a term. The monomials of the support have distinct values by `eq_of_valuation_eq`. -/
theorem exists_valuation_aeval_eq (hD : T5Data k W x t₁ t₂) {f : MvPolynomial (Fin m) k}
    (hf : f ≠ 0) :
    ∃ d ∈ f.support, (∀ d' ∈ f.support,
        W.valuation (laurentMonomial x fun i => (d' i : ℤ)) ≤
          W.valuation (laurentMonomial x fun i => (d i : ℤ))) ∧
      W.valuation (MvPolynomial.aeval x f) = W.valuation (laurentMonomial x fun i => (d i : ℤ)) :=
  T5Bridge.IsValueIndependent.exists_valuation_aeval_eq hD.mem hD.isValueIndependent hf

/-- **The elements `x` are algebraically independent over `k`** (Volume 9, Lemma 9.1.2, part 1). -/
theorem algebraicIndependent (hD : T5Data k W x t₁ t₂) : AlgebraicIndependent k x :=
  T5Bridge.IsValueIndependent.algebraicIndependent hD.mem hD.isValueIndependent

/-- **The value group of `K₀`** (Volume 9, Lemma 9.1.2, part 1). Each nonzero element of `K₀ = k(x)` has the value of a Laurent monomial in `x`. So the value group of `K₀` is generated by the values of `x`. -/
theorem exists_valuation_eq_of_mem_baseField (hD : T5Data k W x t₁ t₂) {c : Ω}
    (hc : c ∈ baseField k x) (hc0 : c ≠ 0) :
    ∃ n : Fin m → ℤ, W.valuation c = W.valuation (laurentMonomial x n) :=
  T5Bridge.IsValueIndependent.exists_valuation_eq hD.mem hD.isValueIndependent hc hc0

/-- **The residue field of `K₀`** (Volume 9, Lemma 9.1.2, part 1). Each element `c` of `K₀` with `w c = 1` has `a ∈ k` with `w (c - a) < 1`. So the residue field of `K₀` is `k`. -/
theorem exists_valuation_sub_lt_of_mem_baseField (hD : T5Data k W x t₁ t₂) {c : Ω}
    (hc : c ∈ baseField k x) (hc1 : W.valuation c = 1) :
    ∃ a : k, W.valuation (c - algebraMap k Ω a) < 1 :=
  T5Bridge.IsValueIndependent.exists_valuation_sub_lt hD.mem hD.isValueIndependent hc hc1

/-- **The field `F` is immediate over `K₀`** (Volume 9, Lemma 9.1.2, part 2). -/
theorem isImmediateOver_secondField (hD : T5Data k W x t₁ t₂) :
    IsImmediateOver W (baseField k x) (secondField k x t₁ t₂) :=
  T5ExchangeBase.isImmediateOver_trans hD.isImmediateOver_one hD.isImmediateOver_two

/-- **The values of an immediate extension of `K₀`** (Volume 9, Lemma 9.1.2, part 2). Let `L` be immediate over `K₀`. Then each nonzero element of `L` has the value of exactly one Laurent monomial `x ^ n`. So each value of `Lˣ` is a combination of the values of `x` with unique coefficients in `ℤ`. -/
theorem existsUnique_valuation_eq_of_isImmediateOver (hD : T5Data k W x t₁ t₂)
    {L : IntermediateField k Ω} (hL : IsImmediateOver W (baseField k x) L) {z : Ω} (hz : z ∈ L)
    (hz0 : z ≠ 0) : ∃! n : Fin m → ℤ, W.valuation z = W.valuation (laurentMonomial x n) := by
  obtain ⟨c, hc, hzc⟩ := hL.1 z hz
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzc
    exact hz0 ((Valuation.zero_iff _).1 hzc)
  obtain ⟨n, hn⟩ := hD.exists_valuation_eq_of_mem_baseField hc hc0
  exact ⟨n, hzc.trans hn, fun n' hn' => hD.eq_of_valuation_eq (hn'.symm.trans (hzc.trans hn))⟩

/-- **The residue field of an immediate extension of `K₀`** (Volume 9, Lemma 9.1.2, part 2). Let `L` be immediate over `K₀`. Then each element `z` of `L` with `w z = 1` has `a ∈ k` with `w (z - a) < 1`. So the residue field of `L` is `k`. -/
theorem exists_valuation_sub_lt_of_isImmediateOver (hD : T5Data k W x t₁ t₂)
    {L : IntermediateField k Ω} (hL : IsImmediateOver W (baseField k x) L) {z : Ω} (hz : z ∈ L)
    (hz1 : W.valuation z = 1) : ∃ a : k, W.valuation (z - algebraMap k Ω a) < 1 := by
  obtain ⟨c, hc, hzc⟩ := hL.2 z hz hz1
  have hc1 : W.valuation c = 1 := by
    rw [← hz1]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hz1])
  obtain ⟨a, ha⟩ := hD.exists_valuation_sub_lt_of_mem_baseField hc hc1
  refine ⟨a, ?_⟩
  have e : z - algebraMap k Ω a = (z - c) + (c - algebraMap k Ω a) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hzc ha

/-- **The value group is `ℤ ^ m`** (Volume 9, Lemma 9.1.2, part 2). Let `L` contain `K₀` and be immediate over `K₀`. Then `n ↦ w (x ^ n)` is an isomorphism of `ℤ ^ m` onto the value group of `W ∩ L`, written additively. This is `Singularity.T4RationalField.valueEquiv`, with the structure of `k`-algebra on `W` that comes from `k ⊆ W`. -/
noncomputable def valueEquiv (hD : T5Data k W x t₁ t₂) {L : IntermediateField k Ω}
    (h₀ : baseField k x ≤ L) (hL : IsImmediateOver W (baseField k x) L) :
    (Fin m → ℤ) ≃+ Additive (W.comap (algebraMap L Ω)).ValueGroupˣ :=
  letI : Algebra k W := ((algebraMap k Ω).codRestrict W.toSubring hD.mem).toAlgebra
  haveI : IsScalarTower k W Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  T4RationalField.valueEquiv hD.isValueIndependent h₀ hL

/-- **The rational rank is `m`** (Volume 9, Lemma 9.1.2, part 2). Let `L` contain `K₀` and be immediate over `K₀`. Then the value group of `W ∩ L` has the rational rank `m`. -/
theorem rationalRank_eq (hD : T5Data k W x t₁ t₂) {L : IntermediateField k Ω}
    (h₀ : baseField k x ≤ L) (hL : IsImmediateOver W (baseField k x) L) :
    rationalRank (W.comap (algebraMap L Ω)) = m := by
  let : Algebra k W := ((algebraMap k Ω).codRestrict W.toSubring hD.mem).toAlgebra
  have : IsScalarTower k W Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact T4RationalField.rationalRank_comap_eq hD.isValueIndependent h₀ hL

/-- **The case `m = 0` does not occur** (Volume 9, Lemma 9.1.3). For `m = 0` each nonzero element of `F` has the value `1`, and the valuation is trivial on `F`. -/
theorem pos (hD : T5Data k W x t₁ t₂) : 0 < m := by
  obtain ⟨z, hz, hz0, h1⟩ := hD.exists_ne_one
  obtain ⟨n, hn, -⟩ :=
    hD.existsUnique_valuation_eq_of_isImmediateOver hD.isImmediateOver_secondField hz hz0
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    apply h1
    rw [hn, show n = 0 from Subsingleton.elim _ _, laurentMonomial_zero, map_one]
  · exact hm

/-- **The rank one.** In the data of Target T5 the valuation ring `W` has Krull dimension `1`. -/
theorem ringKrullDim_eq_one (hD : T5Data k W x t₁ t₂) : ringKrullDim W = 1 :=
  T5SettingSMain.ringKrullDim_eq_one_of_isValueIndependent W hD.isRealValued.exists_pow_lt hD.pos
    hD.isValueIndependent

variable [IsAlgClosed Ω]

/-- **The henselization `F^h` is immediate over `K₀`** (Volume 9, Lemma 9.1.2, part 2, and Section 9.5 before Theorem 9.5.32). Let `Ω` be algebraically closed. Then the henselization of `F` in `Ω` is immediate over `K₀`. The real values make the value group archimedean, and `Singularity.T5SettingSMain.isImmediateOver_of_le_henselization` applies. -/
theorem isImmediateOver_henselization (hD : T5Data k W x t₁ t₂) :
    IsImmediateOver W (baseField k x) (henselization W.valuation (secondField k x t₁ t₂)) :=
  T5SettingSMain.isImmediateOver_of_le_henselization W hD.isRealValued.exists_pow_lt
    hD.isImmediateOver_secondField le_rfl

/-- `K₀ ≤ F^h`. -/
theorem baseField_le_henselization :
    baseField k x ≤ henselization W.valuation (secondField k x t₁ t₂) :=
  baseField_le_secondField.trans (isHenselizationIn_henselization W.valuation _).le

end Lemma

/-! ### The `p`-order -/

section Order

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → Ω}

/-- **Monomial values.** Each nonzero element of `M` has the value of a Laurent monomial in `x`. In additive notation, the values of `Mˣ` lie in the group generated by the values of `x`. -/
def HasMonomialValues (W : ValuationSubring Ω) (x : Fin m → Ω) (M : IntermediateField K Ω) :
    Prop :=
  ∀ z ∈ M, z ≠ 0 → ∃ n : Fin m → ℤ, W.valuation z = W.valuation (laurentMonomial x n)

variable {p : ℕ} [Fact p.Prime] {M : IntermediateField K Ω}

/-- **A `p ^ N`-th power has exponents divisible by `p ^ N`** (Volume 9, Section 9.5, before Theorem 9.5.32). Let the values of `x` be independent, and let `M` have monomial values. If `w z ^ (p ^ N)` is the value of `x ^ n` for some `z ∈ M`, then `p ^ N` divides each `n i`. -/
theorem HasMonomialValues.pow_dvd_of_valuation_pow_eq (hM : HasMonomialValues W x M)
    (hx : IsValueIndependent W x)
    {z : Ω} (hz : z ∈ M) {N : ℕ} {n : Fin m → ℤ}
    (h : W.valuation z ^ (p ^ N) = W.valuation (laurentMonomial x n)) (i : Fin m) :
    (p : ℤ) ^ N ∣ n i := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow (pow_ne_zero _ hp)] at h
    exact (Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hx.1 n) h.symm
  obtain ⟨a, ha⟩ := hM z hz hz0
  rw [ha, ← map_pow, T1DominanceAtValue.laurentMonomial_pow] at h
  have he := T1DominanceAtValue.laurentMonomial_eq_of_valuation_eq hx.2 hx.1 h
  have hi : ((p ^ N : ℕ) : ℤ) * a i = n i := congrFun he i
  exact ⟨a i, by rw [← hi]; push_cast; ring⟩

/-- **A value with a finite `p`-order** (Volume 9, Section 9.5, before Theorem 9.5.32). Let `n i ≠ 0`, and let `N` be larger than the `p`-adic valuation of `n i`. Then the value of `x ^ n` is not a `p ^ N`-th power of a value of `M`. -/
theorem HasMonomialValues.valuation_pow_ne_of_padicValInt_lt (hM : HasMonomialValues W x M)
    (hx : IsValueIndependent W x) {n : Fin m → ℤ} {i : Fin m} (hi : n i ≠ 0) {N : ℕ}
    (hN : padicValInt p (n i) < N) :
    ∀ z ∈ M, W.valuation z ^ (p ^ N) ≠ W.valuation (laurentMonomial x n) := by
  intro z hz h
  rcases (padicValInt_dvd_iff N (n i)).1 (hM.pow_dvd_of_valuation_pow_eq hx hz h i) with h0 | hle
  · exact hi h0
  · omega

/-- **The `p`-order of a value is finite** (Volume 9, Section 9.5, before Theorem 9.5.32). Let `M` have monomial values, and let `z₀ ∈ M` be nonzero with `w z₀ ≠ 1`, that is `ν(z₀) ≠ 0`. Then there is `N` such that `w z₀` is not a `p ^ N`-th power of a value of `M`. -/
theorem HasMonomialValues.exists_valuation_pow_ne (hM : HasMonomialValues W x M)
    (hx : IsValueIndependent W x)
    {z₀ : Ω} (hz₀ : z₀ ∈ M) (hz₀0 : z₀ ≠ 0) (h1 : W.valuation z₀ ≠ 1) :
    ∃ N : ℕ, ∀ z ∈ M, W.valuation z ^ (p ^ N) ≠ W.valuation z₀ := by
  obtain ⟨n, hn⟩ := hM z₀ hz₀ hz₀0
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [laurentMonomial_zero, map_one] at hn
    exact h1 hn
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn0
  have hi' : n i ≠ 0 := hi
  refine ⟨padicValInt p (n i) + 1, fun z hz => ?_⟩
  rw [hn]
  exact hM.valuation_pow_ne_of_padicValInt_lt hx hi' (Nat.lt_succ_self _) z hz

/-- **Condition (V1) for the values of `M`** (Volume 9, Theorem 9.13.1, condition (V1)). Let `M` have monomial values. If `z₀ ∈ M` is nonzero and `w z₀` is a `p ^ j`-th power of a value of `M` for each `j`, then `w z₀ = 1`. In additive notation, `⋂_j p ^ j Γ = 0`. -/
theorem HasMonomialValues.valuation_eq_one_of_forall_pow (hM : HasMonomialValues W x M)
    (hx : IsValueIndependent W x) {z₀ : Ω} (hz₀ : z₀ ∈ M) (hz₀0 : z₀ ≠ 0)
    (h : ∀ j : ℕ, ∃ y ∈ M, W.valuation z₀ = W.valuation y ^ (p ^ j)) : W.valuation z₀ = 1 := by
  by_contra h1
  obtain ⟨N, hN⟩ := hM.exists_valuation_pow_ne (p := p) hx hz₀ hz₀0 h1
  obtain ⟨y, hy, hyN⟩ := h N
  exact hN y hy hyN.symm

variable [IsAlgClosed Ω] [CharP Ω p] {r : ℕ} {L : ℕ → IntermediateField K Ω} {e : ℕ → ℕ}
  {a : ℕ → ℕ → Ω} {κ : ℕ → W.ValueGroup} {s : ℕ → Ω}

/-- **The sum of the exponents is at most the `p`-order** (Volume 9, Theorem 9.5.32, part 2). Let `M` have monomial values and contain `s r`, let `w (s 0)` be the value of `x ^ n`, and let `n i ≠ 0`. Then `e 0 + ... + e (r - 1) ≤ ord_p(n i)`. -/
theorem HasMonomialValues.sum_le_padicValInt (hM : HasMonomialValues W x M)
    (hx : IsValueIndependent W x)
    (h : IsIsoclinicTower W.valuation p r L e a κ s) (hsr : s r ∈ M) {n : Fin m → ℤ}
    (hn : W.valuation (s 0) = W.valuation (laurentMonomial x n)) {i : Fin m} (hi : n i ≠ 0) :
    ∑ j ∈ Finset.range r, e j ≤ padicValInt p (n i) :=
  Nat.lt_succ_iff.1 (h.sum_lt (N := padicValInt p (n i) + 1) M hsr fun z hz => by
    rw [hn]
    exact hM.valuation_pow_ne_of_padicValInt_lt hx hi (Nat.lt_succ_self _) z hz)

/-- **The number of moves is at most the `p`-order** (Volume 9, Theorem 9.5.32, part 2). Let `M` have monomial values and contain `s r`, let `w (s 0)` be the value of `x ^ n`, and let `n i ≠ 0`. Then `r ≤ ord_p(n i)`. This is `IsIsoclinicTower.length_lt` with `N = ord_p(n i) + 1`, and the hypothesis of `length_lt` is proved. -/
theorem HasMonomialValues.length_le_padicValInt (hM : HasMonomialValues W x M)
    (hx : IsValueIndependent W x)
    (h : IsIsoclinicTower W.valuation p r L e a κ s) (hsr : s r ∈ M) {n : Fin m → ℤ}
    (hn : W.valuation (s 0) = W.valuation (laurentMonomial x n)) {i : Fin m} (hi : n i ≠ 0) :
    r ≤ padicValInt p (n i) :=
  Nat.lt_succ_iff.1 (h.length_lt (N := padicValInt p (n i) + 1) M hsr fun z hz => by
    rw [hn]
    exact hM.valuation_pow_ne_of_padicValInt_lt hx hi (Nat.lt_succ_self _) z hz)

/-- **A bound on the number of moves** (Volume 9, Theorem 9.5.32, part 2). Let `M` have monomial values, and let `s₀ ∈ M` with `w s₀ ≠ 1`. Then there is `N` such that each tower of isoclinic additive moves that starts at `s₀` and ends in `M` has less than `N` moves. -/
theorem HasMonomialValues.exists_length_bound (hM : HasMonomialValues W x M)
    (hx : IsValueIndependent W x)
    {s₀ : Ω} (hs₀ : s₀ ∈ M) (h1 : W.valuation s₀ ≠ 1) :
    ∃ N : ℕ, ∀ (r : ℕ) (L : ℕ → IntermediateField K Ω) (e : ℕ → ℕ) (a : ℕ → ℕ → Ω)
      (κ : ℕ → W.ValueGroup) (s : ℕ → Ω), IsIsoclinicTower W.valuation p r L e a κ s →
        s 0 = s₀ → s r ∈ M → r < N := by
  by_cases h0 : s₀ = 0
  · refine ⟨1, fun r L e a κ s h hs0 _ => ?_⟩
    by_contra hr
    exact h.ne_zero (by omega) (hs0.trans h0)
  · obtain ⟨N, hN⟩ := hM.exists_valuation_pow_ne (p := p) hx hs₀ h0 h1
    exact ⟨N, fun r L e a κ s h hs0 hsr => h.length_lt M hsr (by rw [hs0]; exact hN)⟩

end Order

/-! ### Towers in the data of Target T5 -/

section Data

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → Ω} {t₁ t₂ : Ω}

/-- **A field immediate over `K₀` has monomial values** (Volume 9, Lemma 9.1.2, part 2). -/
theorem hasMonomialValues_of_isImmediateOver (hD : T5Data k W x t₁ t₂)
    {L : IntermediateField k Ω} (hL : IsImmediateOver W (baseField k x) L) :
    HasMonomialValues W x L := fun _ hz hz0 =>
  (hD.existsUnique_valuation_eq_of_isImmediateOver hL hz hz0).exists

/-- **The field `F` has monomial values** (Volume 9, Lemma 9.1.2, part 2). -/
theorem hasMonomialValues_secondField (hD : T5Data k W x t₁ t₂) :
    HasMonomialValues W x (secondField k x t₁ t₂) :=
  hD.hasMonomialValues_of_isImmediateOver hD.isImmediateOver_secondField

variable [IsAlgClosed Ω]

/-- **The field `F^h` has monomial values** (Volume 9, Section 9.5, before Theorem 9.5.32). Let `Ω` be algebraically closed. Then each nonzero element of the henselization of `F` in `Ω` has the value of a Laurent monomial in `x`. -/
theorem hasMonomialValues_henselization (hD : T5Data k W x t₁ t₂) :
    HasMonomialValues W x (henselization W.valuation (secondField k x t₁ t₂)) :=
  hD.hasMonomialValues_of_isImmediateOver hD.isImmediateOver_henselization

variable {p : ℕ} [Fact p.Prime]

/-- **The `p`-order of a value of `F^h` is finite** (Volume 9, Section 9.5, before Theorem 9.5.32). In the data of Target T5, let `z₀ ∈ F^h` be nonzero with `w z₀ ≠ 1`. Then there is `N` such that `w z₀` is not a `p ^ N`-th power of a value of `F^h`. -/
theorem exists_valuation_pow_ne (hD : T5Data k W x t₁ t₂) {z₀ : Ω}
    (hz₀ : z₀ ∈ henselization W.valuation (secondField k x t₁ t₂)) (hz₀0 : z₀ ≠ 0)
    (h1 : W.valuation z₀ ≠ 1) :
    ∃ N : ℕ, ∀ z ∈ henselization W.valuation (secondField k x t₁ t₂),
      W.valuation z ^ (p ^ N) ≠ W.valuation z₀ :=
  hD.hasMonomialValues_henselization.exists_valuation_pow_ne hD.isValueIndependent
    hz₀ hz₀0 h1

variable [CharP Ω p] {r : ℕ} {L : ℕ → IntermediateField k Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω}
  {κ : ℕ → W.ValueGroup} {s : ℕ → Ω}

/-- **The number of moves in the data of Target T5** (Volume 9, Theorem 9.5.32, part 2). In the data of Target T5, let a tower of isoclinic additive moves end in `F^h`, let `w (s 0)` be the value of `x ^ n`, and let `n i ≠ 0`. Then `r ≤ ord_p(n i)`. -/
theorem length_le_padicValInt (hD : T5Data k W x t₁ t₂)
    (h : IsIsoclinicTower W.valuation p r L e a κ s)
    (hsr : s r ∈ henselization W.valuation (secondField k x t₁ t₂)) {n : Fin m → ℤ}
    (hn : W.valuation (s 0) = W.valuation (laurentMonomial x n)) {i : Fin m} (hi : n i ≠ 0) :
    r ≤ padicValInt p (n i) :=
  hD.hasMonomialValues_henselization.length_le_padicValInt hD.isValueIndependent
    h hsr hn hi

/-- **The sum of the exponents in the data of Target T5** (Volume 9, Theorem 9.5.32, part 2). In the data of Target T5, let a tower of isoclinic additive moves end in `F^h`, let `w (s 0)` be the value of `x ^ n`, and let `n i ≠ 0`. Then `e 0 + ... + e (r - 1) ≤ ord_p(n i)`. -/
theorem sum_le_padicValInt (hD : T5Data k W x t₁ t₂)
    (h : IsIsoclinicTower W.valuation p r L e a κ s)
    (hsr : s r ∈ henselization W.valuation (secondField k x t₁ t₂)) {n : Fin m → ℤ}
    (hn : W.valuation (s 0) = W.valuation (laurentMonomial x n)) {i : Fin m} (hi : n i ≠ 0) :
    ∑ j ∈ Finset.range r, e j ≤ padicValInt p (n i) :=
  hD.hasMonomialValues_henselization.sum_le_padicValInt hD.isValueIndependent
    h hsr hn hi

/-- **The exponent of the first generator** (Volume 9, Theorem 9.5.32, part 2). In the data of Target T5, let `s 0 ∈ F^h` be nonzero with `w (s 0) ≠ 1`. Then `w (s 0)` is the value of exactly one Laurent monomial `x ^ n`, `n ≠ 0`, and each tower of isoclinic additive moves from `s 0` that ends in `F^h` has `r ≤ ord_p(n i)` for each `i` with `n i ≠ 0`. -/
theorem exists_length_le_padicValInt (hD : T5Data k W x t₁ t₂)
    (h : IsIsoclinicTower W.valuation p r L e a κ s)
    (hs0 : s 0 ∈ henselization W.valuation (secondField k x t₁ t₂)) (hs00 : s 0 ≠ 0)
    (hsr : s r ∈ henselization W.valuation (secondField k x t₁ t₂))
    (h1 : W.valuation (s 0) ≠ 1) :
    ∃ n : Fin m → ℤ, n ≠ 0 ∧ W.valuation (s 0) = W.valuation (laurentMonomial x n) ∧
      ∀ i, n i ≠ 0 → r ≤ padicValInt p (n i) := by
  obtain ⟨n, hn, -⟩ :=
    hD.existsUnique_valuation_eq_of_isImmediateOver hD.isImmediateOver_henselization hs0 hs00
  refine ⟨n, ?_, hn, fun i hi => hD.length_le_padicValInt h hsr hn hi⟩
  rintro rfl
  rw [laurentMonomial_zero, map_one] at hn
  exact h1 hn

/-- **Towers of isoclinic additive moves stop in the data of Target T5** (Volume 9, Theorem 9.5.32, part 2). In the data of Target T5, let `s₀ ∈ F^h` with `w s₀ ≠ 1`, that is `ν(s₀) ≠ 0`. Then there is `N` such that each tower of isoclinic additive moves that starts at `s₀` and ends in `F^h` has less than `N` moves. The hypothesis of `IsIsoclinicTower.length_lt` is proved from Lemma 9.1.2. -/
theorem exists_length_bound (hD : T5Data k W x t₁ t₂) {s₀ : Ω}
    (hs₀ : s₀ ∈ henselization W.valuation (secondField k x t₁ t₂)) (h1 : W.valuation s₀ ≠ 1) :
    ∃ N : ℕ, ∀ (r : ℕ) (L : ℕ → IntermediateField k Ω) (e : ℕ → ℕ) (a : ℕ → ℕ → Ω)
      (κ : ℕ → W.ValueGroup) (s : ℕ → Ω), IsIsoclinicTower W.valuation p r L e a κ s →
        s 0 = s₀ → s r ∈ henselization W.valuation (secondField k x t₁ t₂) → r < N :=
  hD.hasMonomialValues_henselization.exists_length_bound hD.isValueIndependent hs₀ h1

end Data

end T5Data

end Singularity
