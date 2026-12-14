/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G6Defect.Statements
import Singularity.Valuation.T0KernelThreeStep
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation

/-!
# Changing the base: the test case, the class `D_3` and G6.1(c'')

This file states the results of note 44 (after the fixes of the referee report 44a) on a change of the base of a step, and the three forms of G6.1(c'').

* `IsTestCaseData`: the data of note 44, Section 1 (note 38, Section 3.2; note 42, Section 2.1) in the Hahn field `k((x^ℝ))`.
* `BaseChangeTestCase p`: Theorem 3.1 of note 44. The base `E' = k(u, v, t)` gives the distance `λ'_0 = a_1`, not attained, and the letter `D` at level `0`, so `(E', w)` is not a witness of `D_3`.
* `BaseChangeTestCaseGenerators p`: Corollary 3.2 of note 44. The same holds for every generator `w'` of `F` over `E'`.
* `DThreeIffStepLetterXC`: Proposition 4.1 of note 44, with the residue field `k` (44a, Section 6, Fix 1). A function field of transcendence degree `4` with a valuation of rank one is in `D_3` if and only if it has a step with the letter `X` or `C` at level `0`.
* `ReductionThroughChangedBase p`: Theorem 4.2 of note 44, parts (1) and (2).
* `CDoublePrimeA p m`, `CDoublePrimeB p m`, `CDoublePrimeZero p m`: the forms (A), (B) and (0) of G6.1(c''), Definition 5.1 of note 44.

The proved results.

* `sqrt_three_ne_rat_add_rat_mul_sqrt_two`: `s √3 ≠ a + b √2` for rational `a`, `b` and `s ≠ 0`.
* `a1_not_mem_ratGamma` and `a1_not_mem_gamma_add_int_alpha`: fact (F5) of note 44. For `c ∈ ℚ + ℚ √2` and `2 ≤ p`, `c + √3 / p` is not in `ℚ + ℚ √2`, and it is not of the form `g + m √3` with `g ∈ ℚ + ℚ √2` and `m ∈ ℤ`.
* `cDoublePrimeB_of_A` and `cDoublePrimeB_of_zero`: the form (A) implies the form (B), and the form (0) implies the form (B).

* Target: G6 (note 44, Sections 3, 4 and 5).
* Handbook: Volume 9, Definition 14.9.3; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 6 (Defect) and Remark 6.4.5.
* Status: statements. Theorem 3.1, Corollary 3.2, Proposition 4.1 and Theorem 4.2 are proved on paper (note 44, checked in 44a), with cited results for Proposition 4.1 (handbook Lemma 14.9.4(2)) and Theorem 4.2 (note 33, Theorem C). They are not proved in Lean. The forms (A), (B) and (0) of G6.1(c'') are open for each `m ≥ 3`. Fact (F5) and the two implications between the forms are proved here. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 44 and the referee report 44a; tracking issue #1237; issue #1364.

## The choices

The test case lives in the Hahn field `k((x^ℝ))` (`HahnSeries ℝ k`) with the valuation subring of `HahnSeries.addVal`. This field contains `k((x^Γ))` and the levels `E'_j = E'^{1/p^j}`. On paper it is algebraically closed (k is algebraically closed and `ℝ` is divisible), so it contains the algebraic closure `Ω` of note 44. The elements `η`, `s`, `ζ` and `ψ` of note 44 are given by their coefficients. The values in Theorem 3.1 are additive, as in note 44.

In Theorem 4.2 the field `M'_j = F'^{p^j} E'` of note 44 is the field generated over `k` by the `p ^ j`-th powers of the elements of `F'` and by `E'`.

The note 42 form of G6.1(c'') (a base `E' ≤ F`, or `E' ≤ h(F)` finite over a subfield of `F`) implies the form (B), but the converse is not known (44a, Section 7). The form (B) here is the form (B) of note 44, Definition 5.1.
-/

universe u

namespace Singularity.General.G6Defect

open Polynomial Filter Topology

section Exponents

/-- **The group `Γ = ℤ + ℤ √2`** of note 44, Section 1, as a set of real numbers. -/
def Gamma2 : Set ℝ :=
  {x | ∃ m n : ℤ, x = m + n * Real.sqrt 2}

/-- **The group `ℚ Γ = ℚ + ℚ √2`**, as a set of real numbers. -/
def ratGamma : Set ℝ :=
  {x | ∃ a b : ℚ, x = a + b * Real.sqrt 2}

/-- **`√3` is not in `ℚ + ℚ √2`.** For rational `a`, `b` and `s ≠ 0`, `s √3 ≠ a + b √2`. -/
theorem sqrt_three_ne_rat_add_rat_mul_sqrt_two (a b s : ℚ) (hs : s ≠ 0) :
    (s : ℝ) * Real.sqrt 3 ≠ a + b * Real.sqrt 2 := by
  intro h
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hi3 : Irrational (Real.sqrt 3) := by
    simpa using Nat.prime_three.irrational_sqrt
  have hi6 : Irrational (Real.sqrt 6) := by
    have h6 : ¬ IsSquare 6 := by
      rintro ⟨r, hr⟩
      have hr3 : r ≤ 3 := by nlinarith
      interval_cases r <;> omega
    have := (irrational_sqrt_natCast_iff (n := 6)).mpr h6
    simpa using this
  have e6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  by_cases hb : b = 0
  · subst hb
    refine hi3 ⟨a / s, ?_⟩
    push_cast
    field_simp
    simpa [mul_comm] using h.symm
  · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have key : 2 * (s : ℝ) * b * Real.sqrt 6 = 3 * s ^ 2 + 2 * b ^ 2 - a ^ 2 := by
      rw [e6]
      linear_combination (-(a + s * Real.sqrt 3 - b * Real.sqrt 2)) * h + s ^ 2 * h3 +
        b ^ 2 * h2
    refine hi6 ⟨(3 * s ^ 2 + 2 * b ^ 2 - a ^ 2) / (2 * s * b), ?_⟩
    push_cast
    field_simp
    linear_combination key.symm

/-- **Fact (F5) of note 44, second part.** For `c ∈ ℚ + ℚ √2` and `p ≠ 0`, the number `a_1 = c + √3 / p` is not in `ℚ + ℚ √2`. -/
theorem a1_not_mem_ratGamma {c : ℝ} (hc : c ∈ ratGamma) {p : ℕ} (hp : p ≠ 0) :
    c + Real.sqrt 3 / p ∉ ratGamma := by
  rintro ⟨a, b, hab⟩
  obtain ⟨a', b', rfl⟩ := hc
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  refine sqrt_three_ne_rat_add_rat_mul_sqrt_two (p * (a - a')) (p * (b - b')) 1 one_ne_zero ?_
  push_cast
  field_simp at hab
  linear_combination hab

/-- **Fact (F5) of note 44, first part.** For `c ∈ ℚ + ℚ √2` and `2 ≤ p`, the number `a_1 = c + √3 / p` is not of the form `g + m √3` with `g ∈ ℚ + ℚ √2` and `m ∈ ℤ`. So `a_1 ∉ Γ + ℤ α` for `α = √3`. -/
theorem a1_not_mem_gamma_add_int_alpha {c : ℝ} (hc : c ∈ ratGamma) {p : ℕ} (hp : 2 ≤ p) :
    ∀ g ∈ ratGamma, ∀ m : ℤ, c + Real.sqrt 3 / p ≠ g + m * Real.sqrt 3 := by
  rintro g ⟨a, b, rfl⟩ m h
  obtain ⟨a', b', rfl⟩ := hc
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hs : (1 - (p : ℚ) * m) ≠ 0 := by
    intro h0
    have h1 : (p : ℤ) * m = 1 := by exact_mod_cast (sub_eq_zero.mp h0).symm
    have := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  refine sqrt_three_ne_rat_add_rat_mul_sqrt_two (p * (a - a')) (p * (b - b')) _ hs ?_
  push_cast
  field_simp at h
  linear_combination h

end Exponents

section TestCase

variable {k : Type u} [Field k]

/-- **The monomial `x ^ γ`** of the Hahn field `k((x^ℝ))`. -/
noncomputable abbrev monomial (k : Type u) [Field k] (γ : ℝ) : HahnSeries ℝ k :=
  HahnSeries.single γ (1 : k)

/-- **The valuation subring of `k((x^ℝ))`**: the elements `x` with `ν(x) ≥ 0` for the additive valuation `ν = HahnSeries.addVal`. -/
noncomputable def hahnValuationSubring (k : Type u) [Field k] : ValuationSubring (HahnSeries ℝ k) :=
  Valuation.valuationSubring (HahnSeries.addVal ℝ k)

/-- **The data of note 44, Section 1** (note 38, Section 3.2; note 42, Section 2.1), with `α = √3` and `Γ = ℤ + ℤ √2`.

* `γ n ∈ p ^ n Γ`, `0 < γ 0`, and `γ` is strictly increasing with the limit `√3`.
* `g 0 = 0`, `g j ∈ Γ`, `g (j + 1) - g j ∈ (√3 / p ^ j, 2 √3 / p ^ j)`, and `g` has the limit `gInf`.
* `b n ∈ 1 + p Γ`, and `b` is strictly increasing with the limit `β`. `β > gInf + 1`, `b 0 > gInf`, and `β` is not in the `ℚ`-span of `1`, `√2`, `√3` and `gInf`.
* `η = Σ_n x^{γ n}`, `s = Σ_j Σ_{n ≥ j} x^{g j + γ n / p ^ j}` (the sum of the blocks `η_j = x^{g_j} ξ_j`), and `ζ = Σ_n x^{b n}`, given by their coefficients.
* `ψ ∈ u^M k[[u]]` with `M > gInf`, and `ψ` is transcendental over `k(u, v, w, s, ζ)`, where `u = x`, `v = x^{√2}` and `w = η ^ p`. -/
def IsTestCaseData (p : ℕ) (γ g b : ℕ → ℝ) (gInf β M : ℝ) (η s ζ ψ : HahnSeries ℝ k) : Prop :=
  (∀ n, γ n / (p : ℝ) ^ n ∈ Gamma2) ∧ 0 < γ 0 ∧ StrictMono γ ∧
    Tendsto γ atTop (𝓝 (Real.sqrt 3)) ∧
  g 0 = 0 ∧ (∀ j, g j ∈ Gamma2) ∧
    (∀ j, Real.sqrt 3 / (p : ℝ) ^ j < g (j + 1) - g j ∧
      g (j + 1) - g j < 2 * Real.sqrt 3 / (p : ℝ) ^ j) ∧
    Tendsto g atTop (𝓝 gInf) ∧
  (∀ n, ∃ c ∈ Gamma2, b n = 1 + p * c) ∧ StrictMono b ∧ Tendsto b atTop (𝓝 β) ∧
    gInf + 1 < β ∧ gInf < b 0 ∧
    (∀ q₀ q₁ q₂ q₃ : ℚ, β ≠ q₀ + q₁ * Real.sqrt 2 + q₂ * Real.sqrt 3 + q₃ * gInf) ∧
  gInf < M ∧
  η.coeff = (Set.range γ).indicator 1 ∧
  s.coeff = {r | ∃ j n : ℕ, j ≤ n ∧ r = g j + γ n / (p : ℝ) ^ j}.indicator 1 ∧
  ζ.coeff = (Set.range b).indicator 1 ∧
  (∀ r, ψ.coeff r ≠ 0 → ∃ n : ℕ, r = n ∧ M ≤ n) ∧
  Transcendental
    (IntermediateField.adjoin k {monomial k 1, monomial k (Real.sqrt 2), η ^ p, s, ζ}) ψ

/-- **The base `E' = k(u, v, t)`** of note 44, with `u = x`, `v = x^{√2}` and `t = s + ζ + ψ`. -/
noncomputable def testBase (s ζ ψ : HahnSeries ℝ k) : IntermediateField k (HahnSeries ℝ k) :=
  IntermediateField.adjoin k {monomial k 1, monomial k (Real.sqrt 2), s + ζ + ψ}

/-- **The field `F = k(u, v, w, t)`** of note 44, with `w = η ^ p`. -/
noncomputable def testField (p : ℕ) (η s ζ ψ : HahnSeries ℝ k) :
    IntermediateField k (HahnSeries ℝ k) :=
  IntermediateField.adjoin k {monomial k 1, monomial k (Real.sqrt 2), η ^ p, s + ζ + ψ}

/-- **The number `a_1 = min((p + 1) g_1, p g_2) + √3 / p`** of note 44, Section 1. -/
noncomputable def testA1 (p : ℕ) (g : ℕ → ℝ) : ℝ :=
  min ((p + 1) * g 1) (p * g 2) + Real.sqrt 3 / p

end TestCase

/-- **Theorem 3.1 of note 44, the base `k(u, v, t)`.** Let the data be as in note 44, Section 1 (`IsTestCaseData`), with `(p + 1) g_1 ≠ p g_2`. Let `E' = k(u, v, t)`, `F = k(u, v, w, t)`, and `a_1 = min((p + 1) g_1, p g_2) + √3 / p`. Then:

1. `ν(w - c) < a_1` for each `c ∈ E'`, and the supremum of these values is `a_1`. So `λ'_0 = a_1`, and the supremum is not attained. Also `a_1 ∉ ℚ Γ` (this part is proved in `a1_not_mem_ratGamma`).
2. `(E', w)` is a step of `F` with the letter `D` at level `0` (dependent of degree `p`), and some `c` with `c ^ p ∈ E'` (so `c ∈ E'_1`) has `ν(w - c) > a_1`. So `λ'_1 > λ'_0`. On paper `c` is explicit: `c = t^p - x^{p g_1} t + x^{e_0} - ℓ° - ε x^{c_*} (t^{1/p} - x^{γ_0/p})`.
3. `w` is not in the completion of `E'`, and `w` is not a limit of a pseudo Cauchy sequence in `E'` of transcendental type. So `(E', w)` is not a witness of `D_3` (handbook Definition 14.9.3).

It is proved on paper (note 44, Theorem 3.1, with the fixes of 44a, Section 3). It is not proved in Lean. The case `(p + 1) g_1 = p g_2` is open. -/
def BaseChangeTestCase (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (γ g b : ℕ → ℝ) (gInf β M : ℝ)
    (η s ζ ψ : HahnSeries ℝ k),
    p.Prime → IsTestCaseData p γ g b gInf β M η s ζ ψ → ((p : ℝ) + 1) * g 1 ≠ p * g 2 →
      ((∀ c ∈ testBase s ζ ψ, HahnSeries.addVal ℝ k (η ^ p - c) < (testA1 p g : WithTop ℝ)) ∧
        (∀ r : ℝ, r < testA1 p g →
          ∃ c ∈ testBase s ζ ψ, (r : WithTop ℝ) < HahnSeries.addVal ℝ k (η ^ p - c)) ∧
        testA1 p g ∉ ratGamma) ∧
      (IsStep (hahnValuationSubring k) (testField p η s ζ ψ) (testBase s ζ ψ) (η ^ p) ∧
        IsDependentStep (hahnValuationSubring k) (testBase s ζ ψ) (η ^ p) p ∧
        ∃ c, c ^ p ∈ testBase s ζ ψ ∧
          (testA1 p g : WithTop ℝ) < HahnSeries.addVal ℝ k (η ^ p - c)) ∧
      (¬ IsInCompletion (hahnValuationSubring k) (testBase s ζ ψ) (η ^ p) ∧
        ∀ c : ℕ → HahnSeries ℝ k, IsPseudoCauchyIn (hahnValuationSubring k) (testBase s ζ ψ) c →
          IsPseudoLimit (hahnValuationSubring k) c (η ^ p) →
            ¬ IsOfTranscendentalType (hahnValuationSubring k) (testBase s ζ ψ) c)

/-- **Corollary 3.2 of note 44, all generators over `k(u, v, t)`.** In the setting of Theorem 3.1 (`BaseChangeTestCase`), let `w' ∈ F` with `F = E'(w')`. Then `(E', w')` is a step of `F` with the letter `D` at level `0`, `w'` is not in the completion of `E'`, and `w'` is not a limit of a pseudo Cauchy sequence in `E'` of transcendental type. So no generator of `F` over `E'` gives a witness of `D_3`.

It covers only generators: a witness of `D_3` only needs `F ≤ h(E'(t'))`, so the base `E'` with some `t' ∈ h(F)` and `E'(t') ≠ F` is not excluded (44a, Section 4, Fix 5). It is proved on paper (note 44, Corollary 3.2, with the fixes of 44a, Section 4). It is not proved in Lean. -/
def BaseChangeTestCaseGenerators (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (γ g b : ℕ → ℝ) (gInf β M : ℝ)
    (η s ζ ψ : HahnSeries ℝ k),
    p.Prime → IsTestCaseData p γ g b gInf β M η s ζ ψ → ((p : ℝ) + 1) * g 1 ≠ p * g 2 →
      ∀ w' ∈ testField p η s ζ ψ,
        testField p η s ζ ψ = testBase s ζ ψ ⊔ IntermediateField.adjoin k {w'} →
        IsStep (hahnValuationSubring k) (testField p η s ζ ψ) (testBase s ζ ψ) w' ∧
          IsDependentStep (hahnValuationSubring k) (testBase s ζ ψ) w' p ∧
          ¬ IsInCompletion (hahnValuationSubring k) (testBase s ζ ψ) w' ∧
          ∀ c : ℕ → HahnSeries ℝ k, IsPseudoCauchyIn (hahnValuationSubring k) (testBase s ζ ψ) c →
            IsPseudoLimit (hahnValuationSubring k) c w' →
              ¬ IsOfTranscendentalType (hahnValuationSubring k) (testBase s ζ ψ) c

/-- **Proposition 4.1 of note 44, `D_3` is the letter at level `0`.** Let `k` be algebraically closed, let `F` be a function field over `k` inside an algebraically closed field `Ω` with `trdeg_k F = 4`, and let the restriction of `W` to `F` have rank one (its ring has Krull dimension `1`) and the residue field `k`. Then the restriction of `W` to `F` is in `D_3` (`Singularity.T0KernelThreeStep.IsOneStepOverDimThree`, handbook Definition 14.9.3) if and only if `F` has a step `(E, t)` with the letter `X` or `C` at level `0`.

The residue field hypothesis is Fix 1 of 44a, Section 6. It is proved on paper, with handbook Lemma 14.9.4(2) as a cited result. It is not proved in Lean. -/
def DThreeIffStepLetterXC : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (F : IntermediateField k Ω),
    IsFunctionField k F → Algebra.trdeg k F = 4 → ringKrullDim (W.comap (algebraMap F Ω)) = 1 →
    (∀ x ∈ F, W.valuation x ≤ 1 → ∃ c : k, W.valuation (x - algebraMap k Ω c) < 1) →
      (T0KernelThreeStep.IsOneStepOverDimThree k (W.comap (algebraMap F Ω)) ↔
        ∃ (E : IntermediateField k Ω) (t : Ω), IsStep W F E t ∧
          (IsTranscendentalStep W E t ∨ IsInCompletion W E t))

/-- **Theorem 4.2 of note 44, the reduction through a changed base.** Let the restriction of `W` to `F` be in `K3_4`, let `Fh` be the henselization of `F`, and let `F ≤ F' ≤ Fh` with `F'` finite over `F`. Let `(E', t')` be a step of `F'` whose letter at the level `j` is `X` or `C`. Let `M i` be the field generated by the `p ^ i`-th powers of the elements of `F'` and by `E'` (the field `M'_i = F'^{p^i} E'`). Then:

1. `(E', t'^{p^j})` is a step of `M j` with the letter `X` or `C` at level `0`, and the restriction of `W` to `M j` is in `D_3`.
2. For `1 ≤ i ≤ j`, `(E', t'^{p^i})` is a step of `M i`, and `M (i - 1) = M i (t'^{p^{i-1}})`. These are the `j` special ascents.

On paper, local uniformization on `M j` follows from (1) and handbook Lemma 14.9.4(1); local uniformization on `F'` follows from it and the `j` special ascents (note 33, Theorem C(4), Gap 2 `StepRootAscent`); and local uniformization on `F` follows from it and HD for `F'/F` (`HenselianDescent`). These reductions are not stated here. Parts (1) and (2) are proved on paper (note 44, Theorem 4.2, with the fixes of 44a, Section 6). They are not proved in Lean. -/
def ReductionThroughChangedBase (p : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (F Fh F' E' Ej : IntermediateField k Ω) (t' : Ω) (j : ℕ),
    (∃ (_ : Algebra k (W.comap (algebraMap F Ω)))
      (_ : IsScalarTower k (W.comap (algebraMap F Ω)) F),
      IsOpenPair k 4 (W.comap (algebraMap F Ω))) →
    IsHenselization W F Fh → F ≤ F' → F' ≤ Fh →
    (∃ s : Finset Ω, F' = F ⊔ IntermediateField.adjoin k ↑s) →
    IsStep W F' E' t' → IsPerfectionLevel p E' j Ej →
    (IsTranscendentalStep W Ej t' ∨ IsInCompletion W Ej t') →
      let M : ℕ → IntermediateField k Ω := fun i =>
        IntermediateField.adjoin k ((fun x : Ω => x ^ (p ^ i)) '' (F' : Set Ω)) ⊔ E'
      (IsStep W (M j) E' (t' ^ (p ^ j)) ∧
        (IsTranscendentalStep W E' (t' ^ (p ^ j)) ∨ IsInCompletion W E' (t' ^ (p ^ j))) ∧
        T0KernelThreeStep.IsOneStepOverDimThree k (W.comap (algebraMap (M j) Ω))) ∧
      ∀ i, 1 ≤ i → i ≤ j → IsStep W (M i) E' (t' ^ (p ^ i)) ∧
        M (i - 1) = M i ⊔ IntermediateField.adjoin k {t' ^ (p ^ (i - 1))}

/-- **G6.1(c''), form (A)** (note 44, Definition 5.1; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Remark 6.4.5 (what replaces part (c) of target G6.1)). Let `3 ≤ m`, and let `(E, t)` be a step of degree `p` of a pair `F` of `K3_m`. Then `F` itself has a step `(E', t')` whose perfection word contains `I`, `X` or `C`: some level `E'_j = E'^{1/p^j}` is independent of degree `p` (letter `I`), of transcendental type (letter `X`), or has `t'` in its completion (letter `C`). It is open. -/
def CDoublePrimeA (p m : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (F E : IntermediateField k Ω) (t : Ω),
    3 ≤ m → IsDegreePStep k p m W F E t →
      ∃ (E' : IntermediateField k Ω) (t' : Ω), IsStep W F E' t' ∧
        ∃ (j : ℕ) (Ej : IntermediateField k Ω), IsPerfectionLevel p E' j Ej ∧
          (IsIndependentStep W Ej t' p ∨ IsTranscendentalStep W Ej t' ∨ IsInCompletion W Ej t')

/-- **G6.1(c''), form (B)** (note 44, Definition 5.1). Let `3 ≤ m`, let `(E, t)` be a step of degree `p` of a pair `F` of `K3_m`, and let `Fh` be the henselization of `F`. Then there are a field `F'` with `F ≤ F' ≤ Fh` and `F'` finite over `F`, and a step `(E', t')` of `F'` whose perfection word contains `I`, `X` or `C`. The note 42 form (a base in `F`, or in `h(F)` and finite over a subfield of `F`) implies this form; the converse is not known (44a, Section 7). It is open. -/
def CDoublePrimeB (p m : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (F Fh E : IntermediateField k Ω) (t : Ω),
    3 ≤ m → IsDegreePStep k p m W F E t → IsHenselization W F Fh →
      ∃ (F' E' : IntermediateField k Ω) (t' : Ω), F ≤ F' ∧ F' ≤ Fh ∧
        (∃ s : Finset Ω, F' = F ⊔ IntermediateField.adjoin k ↑s) ∧ IsStep W F' E' t' ∧
        ∃ (j : ℕ) (Ej : IntermediateField k Ω), IsPerfectionLevel p E' j Ej ∧
          (IsIndependentStep W Ej t' p ∨ IsTranscendentalStep W Ej t' ∨ IsInCompletion W Ej t')

/-- **G6.1(c''), form (0)** (note 44, Definition 5.1). As the form (B), with the letter `X` or `C` at level `0`. For `m = 4` and `F' = F` this says that `F` is in `D_3` (Proposition 4.1, `DThreeIffStepLetterXC`). It is open. -/
def CDoublePrimeZero (p m : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) (F Fh E : IntermediateField k Ω) (t : Ω),
    3 ≤ m → IsDegreePStep k p m W F E t → IsHenselization W F Fh →
      ∃ (F' E' : IntermediateField k Ω) (t' : Ω), F ≤ F' ∧ F' ≤ Fh ∧
        (∃ s : Finset Ω, F' = F ⊔ IntermediateField.adjoin k ↑s) ∧ IsStep W F' E' t' ∧
        (IsTranscendentalStep W E' t' ∨ IsInCompletion W E' t')

/-- **The form (A) implies the form (B)** (note 44, Definition 5.1). Take `F' = F`. -/
theorem cDoublePrimeB_of_A {p m : ℕ} (h : CDoublePrimeA.{u} p m) : CDoublePrimeB.{u} p m := by
  intro k Ω _ _ _ _ _ _ W F Fh E t hm hstep hFh
  obtain ⟨E', t', hE', j, Ej, hj, hl⟩ := h k Ω W F E t hm hstep
  exact ⟨F, E', t', le_rfl, hFh.1, ⟨∅, by simp⟩, hE', j, Ej, hj, hl⟩

/-- **The form (0) implies the form (B)** (note 44, Definition 5.1). Take the level `j = 0`, where `E'_0 = E'`. -/
theorem cDoublePrimeB_of_zero {p m : ℕ} (h : CDoublePrimeZero.{u} p m) :
    CDoublePrimeB.{u} p m := by
  intro k Ω _ _ _ _ _ _ W F Fh E t hm hstep hFh
  obtain ⟨F', E', t', h1, h2, h3, h4, hl⟩ := h k Ω W F Fh E t hm hstep hFh
  refine ⟨F', E', t', h1, h2, h3, h4, 0, E', fun x => by simp, ?_⟩
  exact Or.inr hl

end Singularity.General.G6Defect
