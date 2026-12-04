/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3LogDerivationModule
import Singularity.Valuation.T3StepRankOneNormalForm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The derivation algebra of Theorem 6.7.4 and Lemma 6.7.1

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D2 of the plan for (UP_m) when the value group is not finitely generated (box C2 of the blueprint L2). It proves the algebra of derivations that Theorem 6.7.4 of the handbook uses, with no valuation. The results are for an arbitrary ring, so they apply both to a good ring and to the ring `k[[ω]]` of the research note R4.9.

## Main results

Lemma 6.7.1. Let `K ⊆ L` be fields of characteristic `p` with `L^p ⊆ K` and `[L : K] = p` (`IsPStep`), and let `θ ∈ L` with `θ ∉ K`.

* `minpoly_eq`, `adjoin_eq_top`: part 1. The minimal polynomial of `θ` is `X^p - θ^p`, and `L = K(θ)`.
* `stepDerivation`, `stepDerivation_self`, `stepDerivation_apply_eq_zero_iff`: part 2. There is a derivation `D_θ` of `L` over `K` with `D_θ θ = 1`, and its kernel is `K`.
* `eq_smul_stepDerivation`, `apply_eq_zero_iff`: part 3. Each derivation `D` of `L` over `K` is `D(θ) D_θ`. If `D ≠ 0`, then its kernel is `K`.
* `exists_pow_eq_smul`, `stepDerivation_pow_eq_zero`: part 4. If `D ≠ 0`, then `D^p = c D` with `c ∈ K`, and `D_θ^p = 0`.
* `derivationOfApplyEqZero`: a derivation of `L` over a smaller ring `k` that kills `K` is a derivation over `K`.

Theorem 6.7.4, Case 1, for a derivation `E` of a ring `R` of characteristic `p`.

* `pow_eq_zero_of_apply_eq_one`: Step 1. If `E^p = c E` and `E t = 1`, then `E^p = 0`.
* `exists_taylor_of_mem_ideal`: the Taylor formula of Step 2 inside an ideal that `E` maps into itself.
* `exists_apply_mul_one_add_eq_zero`, `exists_isUnit_apply_mul_eq_zero`: Step 5. If `E^p = 0`, `E t = 1` and `E ξ ∈ ξ R`, then there is `w ∈ R` with `E (ξ (1 + t w)) = 0`. If `R` is local and `t ∈ 𝔪_R`, then `ξ' = ξ (1 + t w)` is a unit times `ξ`.
* `caseOneBasis`, `caseOneBasis_apply`: Step 3. The ring `R` is free over the kernel of `E`, with the basis `1, t, ..., t^(p-1)`.

Theorem 6.7.4, Case 2, for a derivation `E` of a local ring `R` over a field `k` whose residue field is `k`.

* `pow_eq_self_of_apply_eq_self`: Step 1. If `E^p = c E` and `E y = y` with `y ≠ 0`, then `E^p = E`.
* `apply_mem_maximalIdeal_of_mem`, `apply_mem_maximalIdeal`: Step 1. If `𝔪_R` is spanned by `t` and the `ξ_i`, `E ξ_i ∈ ξ_i R` and `E t ∈ 𝔪_R`, then `E(𝔪_R) ⊆ 𝔪_R` and `E(R) ⊆ 𝔪_R`.
* `exists_zmod_cast_eq_of_pow_eq_self`, `exists_sub_cast_mem_maximalIdeal`: Step 3. The residue of `u_i = E(ξ_i)/ξ_i` is in `F_p`.
* `exists_isUnit_gradingProj_eq_mul`: Step 4. The eigenvector `ξ'_i = e_(a_i)(ξ_i)` is a unit times `ξ_i`.
* `exists_weightSpace_span_eq`: Step 5. There is an eigenvector `t'` such that `𝔪_R` is spanned by `t'` and the `ξ'_i`.
* `caseTwoMonomial`, `apply_caseTwoMonomial_eq_zero`, `apply_mul_pow_val_neg_eq_zero`: Step 6. The monomials `x_i` and the element `t*` are in the kernel of `E`.
* `linearIndependent_caseTwoValues`: Step 6. The values of the `x_i` stay linearly independent over `ℤ`.

The normal forms in terms of the module `J_R(D)` of box D1.

* `caseOne_normalForm`: if `D(t)` generates `J_R(D)`, then `E = D/D(t)` has `J_R(E) = R` and `E t = 1`.
* `caseTwo_normalForm`: if `D(ξ_1)/ξ_1` generates `J_R(D)`, then `E = (ξ_1/D(ξ_1)) D` has `J_R(E) = R` and `E ξ_1 = ξ_1`.
* `caseTwo_apply_mem_maximalIdeal`: if moreover `D(t)` does not generate `J_R(D)`, then `E t ∈ 𝔪_R`.
* `restrictDerivation`: a derivation of `K` that maps `R` into `R` is a derivation of `R`.

## The proof

Lemma 6.7.1 follows the handbook. The polynomial `X^p - θ^p` is irreducible, because `θ^p` is not a `p`-th power in `K`. The derivative `d/dX` maps the ideal of `X^p - θ^p` into the kernel of `P ↦ P(θ)`, because `p θ^(p-1) = 0`. So `P(θ) ↦ P'(θ)` is a well defined linear map (`LinearMap.liftOfSurjective`), and it is a derivation. The kernel of `D_θ` is an intermediate field of `L/K` that does not contain `θ`, so its degree over `K` divides `p` and is not `p`. The map `D^p` is a derivation in characteristic `p`, so part 3 gives `D^p = c D`, and `D c = 0` gives `c ∈ K`.

Case 1. Since `E^(p-1)(1) = 0`, the identity `E^p = c E` at `t` gives `c = 0`. The Taylor formula for `E` relative to the ideal `ξ R` writes `ξ = Σ t^i b_i` with `E b_i = 0` and `b_i ∈ ξ R`. So `b_0 = ξ (1 + t w)`. This replaces the explicit projection `π` of Step 2 by the same Taylor formula. The basis is `Singularity.taylorBasis` for one derivation.

Case 2. The proof of Step 3 is the recursion of the handbook: `P_0 = 1`, `P_(n+1) = E(P_n) + u P_n`, `E^n(ξ) = P_n ξ` and `P_n ≡ u^n`. Then `P_p = u`, so the residue `λ` of `u` has `λ^p = λ`, and the `p + 1` elements `λ` and `0, 1, ..., p - 1` cannot all be distinct roots of `X^p - X`. Step 4 applies `T3StepRankOne.gradingProj_sub_mem` with the ideal `ξ 𝔪_R`. For Step 5, `t = Σ_a e_a(t)`, so some `t' = e_(a_0)(t)` is not in `(ξ') + 𝔪_R^2`. Write `t' = c t + z` with `z ∈ (ξ')`. Then `c` is a unit, so `t ∈ (ξ', t')`. This gives `𝔪_R = (ξ', t')` with no use of Nakayama's lemma. For Step 6 the file uses the lift `(-a).val ∈ ℕ` of `-a ∈ F_p`, so all monomials have exponents in `ℕ`: `x_(i_1) = ξ'_(i_1)^p`, `x_i = ξ'_i ξ'_(i_1)^((-a_i).val)` and `t* = t' ξ'_(i_1)^((-a_0).val)`. These exponent vectors are a basis of the lattice `Λ_0` of the handbook.

## The scope of the result

* The valuation, the good ring and the henselization are not in this file. Step 4 of Case 1 (the ring `S = R ∩ F` is local, essentially of finite type, with the residue field `k` and the dimension of `R`) is in `Singularity/Valuation/T3StepKernelRing.lean`. The regularity of `S` and Steps 7 and 8 of Case 2 (the count of degrees) are not proved here. They are box D8 of the plan.
* The hypothesis `t ∉ (ξ') + 𝔪_R^2` of Step 5 of Case 2 holds when `(ξ, t)` is a regular system of parameters. The file does not prove this.
* Lemma 6.7.1 is proved in full. The results use no quoted literature and no named hypothesis.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.7: Lemma 6.7.1, Lemma 6.7.3, part 4, and Theorem 6.7.4, Case 1, Steps 1 to 3 and 5, and Case 2, Steps 1 to 6. Chapter 7 has no restatement of Section 6.7.
* The research notes on Target T3: A11 (link L9, part (a)) and R4 (R4.9, Cases 1 and 2), and the blueprint L2, box C2.
-/

namespace Singularity

namespace T3StepDerivationAlgebra

open Polynomial Module Finset IsLocalRing

/-! ### Lemma 6.7.1 -/

section StepDerivation

/-- **The setting of Lemma 6.7.1.** The field `L` is an extension of `K` with `L^p ⊆ K` and `[L : K] = p`. -/
structure IsPStep (K L : Type*) [Field K] [Field L] [Algebra K L] (p : ℕ) : Prop where
  exists_pow : ∀ x : L, ∃ c : K, algebraMap K L c = x ^ p
  finrank_eq : finrank K L = p

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- If `θ ∉ K` and `θ^p = g`, then `g` is not a `p`-th power in `K`. -/
theorem not_pow_eq {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) {g : K}
    (hg : algebraMap K L g = θ ^ p) (b : K) : b ^ p ≠ g := by
  intro hb
  apply hθ
  refine ⟨b, ?_⟩
  have h1 : (algebraMap K L b - θ) ^ p = 0 := by
    rw [sub_pow_char, ← map_pow, hb, hg, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff hp.out.ne_zero).mp h1)

omit hp [CharP L p] in
theorem aeval_X_pow_sub_C {θ : L} {g : K} (hg : algebraMap K L g = θ ^ p) :
    aeval θ (X ^ p - C g) = 0 := by
  rw [map_sub, map_pow, aeval_X, aeval_C, hg, sub_self]

/-- **Lemma 6.7.1, part 1.** If `θ ∉ K` and `θ^p = g ∈ K`, then `X^p - g` is the minimal polynomial of `θ` over `K`. -/
theorem minpoly_eq {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) {g : K}
    (hg : algebraMap K L g = θ ^ p) : minpoly K θ = X ^ p - C g :=
  (minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime hp.out (not_pow_eq hθ hg)) (aeval_X_pow_sub_C hg)
    (monic_X_pow_sub_C g hp.out.ne_zero)).symm

omit [CharP L p] in
theorem isIntegral_of_isPStep (h : IsPStep K L p) (θ : L) : IsIntegral K θ := by
  obtain ⟨g, hg⟩ := h.exists_pow θ
  refine ⟨X ^ p - C g, monic_X_pow_sub_C g hp.out.ne_zero, ?_⟩
  rw [← aeval_def]
  exact aeval_X_pow_sub_C hg

/-- **Lemma 6.7.1, part 1.** If `θ ∉ K`, then `L = K(θ)`. -/
theorem adjoin_eq_top (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) :
    IntermediateField.adjoin K {θ} = ⊤ := by
  obtain ⟨g, hg⟩ := h.exists_pow θ
  have : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (by rw [h.finrank_eq]; exact hp.out.pos)
  refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
  rw [IntermediateField.adjoin.finrank (isIntegral_of_isPStep h θ), minpoly_eq hθ hg,
    natDegree_X_pow_sub_C, IntermediateField.finrank_top', h.finrank_eq]

/-- If `θ ∉ K`, then each element of `L` is `P(θ)` for a polynomial `P` over `K`. -/
theorem aeval_surjective (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) :
    Function.Surjective (aeval (R := K) θ) := by
  intro f
  have hf : f ∈ (aeval (R := K) θ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (isIntegral_of_isPStep h θ).isAlgebraic, adjoin_eq_top h hθ,
      IntermediateField.top_toSubalgebra]
    exact Algebra.mem_top
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, hP⟩

/-- The kernel of `P ↦ P(θ)` is in the kernel of `P ↦ P'(θ)`, because `p θ^(p-1) = 0`. -/
theorem ker_aeval_le (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) :
    LinearMap.ker (aeval (R := K) θ).toLinearMap ≤
      LinearMap.ker ((aeval (R := K) θ).toLinearMap ∘ₗ derivative) := by
  intro P hP
  rw [LinearMap.mem_ker] at hP ⊢
  obtain ⟨g, hg⟩ := h.exists_pow θ
  have hdvd : minpoly K θ ∣ P := minpoly.dvd K θ hP
  rw [minpoly_eq hθ hg] at hdvd
  obtain ⟨Q, rfl⟩ := hdvd
  have h1 : aeval θ (derivative (X ^ p - C g : K[X])) = 0 := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    simp only [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, derivative_mul, map_add, map_mul,
    aeval_X_pow_sub_C hg, h1, zero_mul, add_zero]

/-- The `K`-linear map `P(θ) ↦ P'(θ)` of `L`. -/
noncomputable def stepLinearMap (h : IsPStep K L p) {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) : L →ₗ[K] L :=
  LinearMap.liftOfSurjective (aeval_surjective h hθ)
    ⟨(aeval (R := K) θ).toLinearMap ∘ₗ derivative, ker_aeval_le h hθ⟩

theorem stepLinearMap_aeval (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    (P : K[X]) : stepLinearMap h hθ (aeval θ P) = aeval θ (derivative P) :=
  LinearMap.equivOfSurjective_apply (aeval_surjective h hθ) (ker_aeval_le h hθ)

/-- **Lemma 6.7.1, part 2.** The derivation `D_θ` of `L` over `K` with `D_θ (P(θ)) = P'(θ)`. -/
noncomputable def stepDerivation (h : IsPStep K L p) {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) : Derivation K L L :=
  Derivation.mk' (stepLinearMap h hθ) fun a b => by
    obtain ⟨P, rfl⟩ := aeval_surjective h hθ a
    obtain ⟨Q, rfl⟩ := aeval_surjective h hθ b
    rw [← map_mul, stepLinearMap_aeval, stepLinearMap_aeval, stepLinearMap_aeval, derivative_mul,
      map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]
    ring

theorem stepDerivation_apply (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    (f : L) : stepDerivation h hθ f = stepLinearMap h hθ f :=
  rfl

theorem stepDerivation_aeval (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    (P : K[X]) : stepDerivation h hθ (aeval θ P) = aeval θ (derivative P) :=
  stepLinearMap_aeval h hθ P

/-- **Lemma 6.7.1, part 2.** `D_θ θ = 1`. -/
theorem stepDerivation_self (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) :
    stepDerivation h hθ θ = 1 := by
  have h1 := stepDerivation_aeval h hθ X
  rwa [aeval_X, derivative_X, map_one] at h1

/-- The kernel of a derivation of `L` over `K`, as an intermediate field. -/
def kerField (D : Derivation K L L) : IntermediateField K L where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a * b) = 0
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' x hx := by
    change D x = 0 at hx
    change D x⁻¹ = 0
    rw [D.leibniz_inv, hx, smul_zero]

theorem mem_kerField {D : Derivation K L L} {x : L} : x ∈ kerField D ↔ D x = 0 :=
  Iff.rfl

/-- **Lemma 6.7.1, part 2.** The kernel of `D_θ` is `K`. -/
theorem stepDerivation_apply_eq_zero_iff (h : IsPStep K L p) {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) {f : L} :
    stepDerivation h hθ f = 0 ↔ f ∈ Set.range (algebraMap K L) := by
  constructor
  · intro hf
    have : FiniteDimensional K L :=
      Module.finite_of_finrank_pos (by rw [h.finrank_eq]; exact hp.out.pos)
    have hdvd : finrank K (kerField (stepDerivation h hθ)) ∣ p := by
      have := IntermediateField.finrank_dvd_of_le_right (le_top : kerField (stepDerivation h hθ) ≤ ⊤)
      rwa [IntermediateField.finrank_top', h.finrank_eq] at this
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · have hbot := IntermediateField.finrank_eq_one_iff.mp h1
      have hmem : f ∈ kerField (stepDerivation h hθ) := hf
      rw [hbot] at hmem
      exact IntermediateField.mem_bot.mp hmem
    · have htop : kerField (stepDerivation h hθ) = ⊤ :=
        IntermediateField.eq_of_le_of_finrank_eq le_top
          (by rw [h1, IntermediateField.finrank_top', h.finrank_eq])
      have hmem : θ ∈ kerField (stepDerivation h hθ) := by
        rw [htop]
        exact IntermediateField.mem_top
      have h2 : stepDerivation h hθ θ = 0 := hmem
      rw [stepDerivation_self] at h2
      exact absurd h2 one_ne_zero
  · rintro ⟨c, rfl⟩
    exact (stepDerivation h hθ).map_algebraMap c

/-- **Lemma 6.7.1, part 3.** Each derivation `D` of `L` over `K` is `D(θ) D_θ`. -/
theorem eq_smul_stepDerivation (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    (D : Derivation K L L) : D = D θ • stepDerivation h hθ := by
  ext f
  obtain ⟨P, rfl⟩ := aeval_surjective h hθ f
  rw [Derivation.smul_apply, Derivation.map_aeval, stepDerivation_aeval, smul_eq_mul, smul_eq_mul,
    mul_comm]

theorem apply_ne_zero_of_ne_zero (h : IsPStep K L p) {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) {D : Derivation K L L} (hD : D ≠ 0) : D θ ≠ 0 := by
  intro h0
  apply hD
  rw [eq_smul_stepDerivation h hθ D, h0, zero_smul]

/-- **Lemma 6.7.1, part 3.** If `D ≠ 0`, then the kernel of `D` is `K`. -/
theorem apply_eq_zero_iff (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {D : Derivation K L L} (hD : D ≠ 0) {f : L} : D f = 0 ↔ f ∈ Set.range (algebraMap K L) := by
  rw [← stepDerivation_apply_eq_zero_iff h hθ, eq_smul_stepDerivation h hθ D,
    Derivation.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right]
  exact apply_ne_zero_of_ne_zero h hθ hD

/-- **Lemma 6.7.1, part 4.** If `D ≠ 0` is a derivation of `L` over `K`, then `D^p = c D` with `c ∈ K`. -/
theorem exists_pow_eq_smul (h : IsPStep K L p) {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {D : Derivation K L L} (hD : D ≠ 0) :
    ∃ c : K, ∀ f, (D.toLinearMap ^ p) f = algebraMap K L c * D f := by
  have hDθ := apply_ne_zero_of_ne_zero h hθ hD
  set c := (D.toLinearMap ^ p) θ / D θ with hc
  have hpow : ∀ f, (D.toLinearMap ^ p) f = c * D f := by
    intro f
    have h1 := DFunLike.congr_fun (eq_smul_stepDerivation h hθ (T3StepRankOne.powChar D p)) f
    have h2 := DFunLike.congr_fun (eq_smul_stepDerivation h hθ D) f
    rw [Derivation.smul_apply, smul_eq_mul, T3StepRankOne.powChar_apply,
      T3StepRankOne.powChar_apply] at h1
    rw [Derivation.smul_apply, smul_eq_mul] at h2
    rw [h1, h2, hc]
    field_simp
  have hDc : D c = 0 := T3StepRankOne.apply_eq_zero_of_pow_eq_mul hD p hpow
  obtain ⟨c', hc'⟩ := (apply_eq_zero_iff h hθ hD).mp hDc
  exact ⟨c', fun f => by rw [hc', hpow]⟩

/-- **Lemma 6.7.1, as a derivation over `K`.** A derivation of `L` over a ring `k` that kills `K` is a derivation of `L` over `K`. -/
def derivationOfApplyEqZero {k : Type*} [CommRing k] [Algebra k L] (D : Derivation k L L)
    (hD : ∀ c : K, D (algebraMap K L c) = 0) : Derivation K L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz, hD, smul_zero,
          add_zero, smul_eq_mul] }
    fun a b => D.leibniz a b

@[simp]
theorem derivationOfApplyEqZero_apply {k : Type*} [CommRing k] [Algebra k L]
    (D : Derivation k L L) (hD : ∀ c : K, D (algebraMap K L c) = 0) (f : L) :
    derivationOfApplyEqZero D hD f = D f :=
  rfl

end StepDerivation

/-! ### Theorem 6.7.4, Case 1 -/

section CaseOne

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {p : ℕ} [hp : Fact p.Prime]
  (E : Derivation k R R)

theorem pow_succ_apply_one (n : ℕ) : (E.toLinearMap ^ (n + 1)) 1 = 0 := by
  rw [pow_succ, Module.End.mul_apply]
  change (E.toLinearMap ^ n) (E 1) = 0
  rw [E.map_one_eq_zero, map_zero]

/-- **Theorem 6.7.4, Case 1, Step 1.** If `E^p = c E` and `E t = 1`, then `E^p = 0`. -/
theorem pow_eq_zero_of_apply_eq_one {c : R} (hc : ∀ f, (E.toLinearMap ^ p) f = c * E f) {t : R}
    (ht : E t = 1) : E.toLinearMap ^ p = 0 := by
  have hc0 : c = 0 := by
    have h1 := hc t
    rw [ht, mul_one] at h1
    rw [← h1]
    obtain ⟨n, hn⟩ : ∃ n, p = n + 1 + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
    rw [hn, pow_succ, Module.End.mul_apply]
    change (E.toLinearMap ^ (n + 1)) (E t) = 0
    rw [ht, pow_succ_apply_one]
  refine LinearMap.ext fun f => ?_
  rw [hc, hc0, zero_mul, LinearMap.zero_apply]

/-- The iterates of `E` map an ideal that is stable under `E` into itself. -/
theorem pow_apply_mem_of_mem {I : Ideal R} (hI : ∀ a ∈ I, E a ∈ I) (n : ℕ) {a : R}
    (ha : a ∈ I) : (E.toLinearMap ^ n) a ∈ I := by
  induction n with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hI _ ih

/-- **Theorem 6.7.4, Case 1, Step 1.** If `E ξ ∈ ξ R`, then `E` maps `ξ R` into itself. -/
theorem apply_mem_span_singleton {ξ : R} (hξ : E ξ ∈ Ideal.span {ξ}) :
    ∀ a ∈ Ideal.span {ξ}, E a ∈ Ideal.span {ξ} := by
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [E.leibniz, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hξ)
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ξ))

variable [CharP R p]

/-- **The Taylor formula inside an ideal.** Let `E^p = 0`, let `E y = 1`, and let `I` be an ideal that `E` maps into itself. Then each `a ∈ I` is `Σ_(i<p) y^i b_i` with `b_i ∈ I` and `E b_i = 0`. -/
theorem exists_taylor_of_mem_ideal (hE : E.toLinearMap ^ p = 0) {y : R} (hy : E y = 1)
    (I : Ideal R) (hI : ∀ a ∈ I, E a ∈ I) {a : R} (ha : a ∈ I) :
    ∃ b : ℕ → R, (∀ i, b i ∈ I ∧ E (b i) = 0) ∧ a = ∑ i ∈ range p, y ^ i * b i := by
  suffices h : ∀ m ≤ p, ∀ a ∈ I, (E.toLinearMap ^ m) a = 0 →
      ∃ b : ℕ → R, (∀ i, b i ∈ I ∧ E (b i) = 0) ∧ a = ∑ i ∈ range m, y ^ i * b i from
    h p le_rfl a ha (by rw [hE, LinearMap.zero_apply])
  intro m
  induction m with
  | zero =>
    intro _ a _ h0
    refine ⟨0, fun i => ⟨I.zero_mem, map_zero E⟩, ?_⟩
    simpa using h0
  | succ m ih =>
    intro hm a ha h0
    set c := (E.toLinearMap ^ m) a with hc
    have hc0 : E c = 0 := by
      rw [pow_succ', Module.End.mul_apply] at h0
      exact h0
    have hcI : c ∈ I := pow_apply_mem_of_mem E hI m ha
    obtain ⟨n, hn⟩ := exists_natCast_mul_factorial_eq_one (A := R) p (m := m) (by omega)
    have hnc : E ((n : R) * c) = 0 := by simp [Derivation.leibniz, hc0]
    have hncI : (n : R) * c ∈ I := I.mul_mem_left _ hcI
    have h1 : (E.toLinearMap ^ m) (a - y ^ m * ((n : R) * c)) = 0 := by
      rw [map_sub, derivation_pow_apply_mul_of_eq_zero E _ _ hnc,
        derivation_pow_apply_pow_self E hy, ← hc, ← mul_assoc, mul_comm (m.factorial : R),
        hn, one_mul, sub_self]
    have hI' : a - y ^ m * ((n : R) * c) ∈ I := I.sub_mem ha (I.mul_mem_left _ hncI)
    obtain ⟨b, hb, hsum⟩ := ih (by omega) _ hI' h1
    refine ⟨Function.update b m ((n : R) * c), fun i => ?_, ?_⟩
    · rcases eq_or_ne i m with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hncI, hnc⟩
      · simp only [Function.update_of_ne hi]
        exact hb i
    · rw [sum_range_succ, Function.update_self]
      have h2 : ∑ i ∈ range m, y ^ i * Function.update b m ((n : R) * c) i =
          ∑ i ∈ range m, y ^ i * b i :=
        sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (Nat.ne_of_lt (mem_range.mp hi))]
      rw [h2, ← hsum]
      ring

/-- **Theorem 6.7.4, Case 1, Step 5.** Let `E^p = 0`, `E t = 1` and `E ξ ∈ ξ R`. Then there is `w ∈ R` with `E (ξ (1 + t w)) = 0`. -/
theorem exists_apply_mul_one_add_eq_zero (hE : E.toLinearMap ^ p = 0) {t : R} (ht : E t = 1)
    {ξ : R} (hξ : E ξ ∈ Ideal.span {ξ}) : ∃ w : R, E (ξ * (1 + t * w)) = 0 := by
  obtain ⟨b, hb, hsum⟩ := exists_taylor_of_mem_ideal E hE ht (Ideal.span {ξ})
    (apply_mem_span_singleton E hξ) (Ideal.mem_span_singleton_self ξ)
  choose v hv using fun i => Ideal.mem_span_singleton'.mp (hb i).1
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
  refine ⟨-∑ i ∈ range (p - 1), t ^ i * v (i + 1), ?_⟩
  have h2 : ξ = b 0 + t * ∑ i ∈ range (p - 1), t ^ i * b (i + 1) := by
    conv_lhs => rw [hsum, hp1, sum_range_succ']
    rw [pow_zero, one_mul, mul_sum, add_comm]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    ring
  have hS : ∑ i ∈ range (p - 1), t ^ i * b (i + 1) =
      ξ * ∑ i ∈ range (p - 1), t ^ i * v (i + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← hv]; ring
  have key : ξ * (1 + t * -∑ i ∈ range (p - 1), t ^ i * v (i + 1)) = b 0 := by
    linear_combination h2 + t * hS
  rw [key]
  exact (hb 0).2

/-- In a local ring, `1 + z` is a unit for `z ∈ 𝔪_R`. -/
theorem isUnit_one_add_of_mem [IsLocalRing R] {z : R} (hz : z ∈ maximalIdeal R) :
    IsUnit (1 + z) := by
  by_contra h
  have h1 : 1 + z ∈ maximalIdeal R := (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h)
  have h2 := (maximalIdeal R).sub_mem h1 hz
  rw [add_sub_cancel_right] at h2
  exact (maximalIdeal R).ne_top_iff_one.mp (maximalIdeal.isMaximal R).ne_top h2

/-- **Theorem 6.7.4, Case 1, Step 5.** In a local ring with `t ∈ 𝔪_R`, the element `ξ' = ξ w` of the kernel of `E` is a unit `w` times `ξ`, and `w - 1 ∈ t R`. -/
theorem exists_isUnit_apply_mul_eq_zero [IsLocalRing R] (hE : E.toLinearMap ^ p = 0) {t : R}
    (ht : E t = 1) (htm : t ∈ maximalIdeal R) {ξ : R} (hξ : E ξ ∈ Ideal.span {ξ}) :
    ∃ w : R, IsUnit w ∧ w - 1 ∈ Ideal.span {t} ∧ E (ξ * w) = 0 := by
  obtain ⟨w, hw⟩ := exists_apply_mul_one_add_eq_zero E hE ht hξ
  refine ⟨1 + t * w, isUnit_one_add_of_mem ((maximalIdeal R).mul_mem_right w htm), ?_, hw⟩
  rw [add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t)

/-- An element is in the kernel subalgebra `constants (fun _ => E)` if and only if `E` kills it. -/
theorem mem_constants_unit {f : R} : f ∈ constants (fun _ : Unit => E) ↔ E f = 0 :=
  mem_constantsOn.trans ⟨fun h => h () (Set.mem_univ _), fun h _ _ => h⟩

/-- **Theorem 6.7.4, Case 1, Step 3.** If `E^p = 0` and `E t = 1`, then `R` is free over the kernel of `E`, with the basis `1, t, ..., t^(p-1)`. -/
noncomputable def caseOneBasis (hE : E.toLinearMap ^ p = 0) {t : R} (ht : E t = 1) :
    Module.Basis (Fin p) (constants fun _ : Unit => E) R :=
  (taylorBasis (fun _ : Unit => E) (fun _ => t) p (fun _ _ _ => rfl) (fun _ => hE)
    (fun _ _ => by simp [ht])).reindex (Equiv.funUnique Unit (Fin p))

theorem caseOneBasis_apply (hE : E.toLinearMap ^ p = 0) {t : R} (ht : E t = 1) (j : Fin p) :
    caseOneBasis E hE ht j = t ^ (j : ℕ) := by
  rw [caseOneBasis, Module.Basis.reindex_apply, taylorBasis_apply, taylorMonomial]
  simp

end CaseOne

/-- **Lemma 6.7.1, part 4.** `D_θ^p = 0`. -/
theorem stepDerivation_pow_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    [Fact p.Prime] [CharP L p] (h : IsPStep K L p) {θ : L}
    (hθ : θ ∉ Set.range (algebraMap K L)) : (stepDerivation h hθ).toLinearMap ^ p = 0 := by
  have hD : stepDerivation h hθ ≠ 0 := fun h0 => by
    have h1 := stepDerivation_self h hθ
    rw [h0, Derivation.zero_apply] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := exists_pow_eq_smul h hθ hD
  exact pow_eq_zero_of_apply_eq_one _ hc (stepDerivation_self h hθ)

/-! ### Theorem 6.7.4, Case 2 -/

section CaseTwo

attribute [local instance] charP_moduleEnd

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {p : ℕ} [hp : Fact p.Prime]
  (E : Derivation k R R)

omit hp in
/-- **Theorem 6.7.4, Case 2, Step 1.** If `E^p = c E` and `E y = y` with `y ≠ 0` in a domain, then `E^p = E`. -/
theorem pow_eq_self_of_apply_eq_self [IsDomain R] {c : R}
    (hc : ∀ f, (E.toLinearMap ^ p) f = c * E f) {y : R} (hy : E y = y) (hy0 : y ≠ 0) :
    E.toLinearMap ^ p = E.toLinearMap := by
  have hiter : ∀ n : ℕ, (E.toLinearMap ^ n) y = y := by
    intro n
    induction n with
    | zero => rw [pow_zero, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply]
      change (E.toLinearMap ^ n) (E y) = y
      rw [hy, ih]
  have hc1 : c = 1 := by
    have h1 := hc y
    rw [hiter, hy] at h1
    have h2 : (c - 1) * y = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hy0)
  refine LinearMap.ext fun f => ?_
  rw [hc, hc1, one_mul]
  rfl

variable [IsLocalRing R]

/-- **Theorem 6.7.4, Case 2, Step 1.** Let `𝔪_R` be spanned by `t` and the `ξ_i`, let `E ξ_i ∈ ξ_i R` and let `E t ∈ 𝔪_R`. Then `E(𝔪_R) ⊆ 𝔪_R`. -/
theorem apply_mem_maximalIdeal_of_mem {ι : Type*} (ξ : ι → R) (t : R)
    (hm : maximalIdeal R = Ideal.span (insert t (Set.range ξ)))
    (hξ : ∀ i, E (ξ i) ∈ Ideal.span {ξ i}) (hb : E t ∈ maximalIdeal R) {f : R}
    (hf : f ∈ maximalIdeal R) : E f ∈ maximalIdeal R := by
  have hsub : ∀ g ∈ insert t (Set.range ξ), g ∈ maximalIdeal R := fun g hg => by
    rw [hm]
    exact Ideal.subset_span hg
  have hgen : ∀ g ∈ insert t (Set.range ξ), E g ∈ maximalIdeal R := by
    rintro g (rfl | ⟨i, rfl⟩)
    · exact hb
    · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hξ i)
      rw [← hu]
      exact (maximalIdeal R).mul_mem_left u
        (hsub _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  rw [hm] at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact hgen g hg
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb' => rw [map_add]; exact add_mem ha hb'
  | smul a g hg h =>
    rw [smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem ((maximalIdeal R).mul_mem_left a h) ((maximalIdeal R).mul_mem_right _ ?_)
    rw [hm]
    exact hg

/-- **Theorem 6.7.4, Case 2, Step 1.** If each element of `R` is a constant of `k` modulo `𝔪_R` and `E(𝔪_R) ⊆ 𝔪_R`, then `E(R) ⊆ 𝔪_R`. -/
theorem apply_mem_maximalIdeal
    (hres : ∀ f : R, ∃ c : k, f - algebraMap k R c ∈ maximalIdeal R)
    (hEm : ∀ f ∈ maximalIdeal R, E f ∈ maximalIdeal R) (f : R) : E f ∈ maximalIdeal R := by
  obtain ⟨c, hc⟩ := hres f
  have h1 := hEm _ hc
  rwa [map_sub, E.map_algebraMap, sub_zero] at h1

omit [IsLocalRing R] in
/-- The roots of `X^p - X` in a field of characteristic `p` are the elements of `F_p`. -/
theorem exists_zmod_cast_eq_of_pow_eq_self {F : Type*} [Field F] [CharP F p] {c : F}
    (hc : c ^ p = c) : ∃ a : ZMod p, (ZMod.cast a : F) = c := by
  by_contra hnot
  simp only [not_exists] at hnot
  have hinj : Function.Injective fun o : Option (ZMod p) => o.elim c fun a => (ZMod.cast a : F) := by
    rintro (_ | a) (_ | b) hab
    · rfl
    · exact absurd hab.symm (hnot b)
    · exact absurd hab (hnot a)
    · exact congrArg some ((ZMod.castHom (dvd_refl p) F).injective hab)
  have h0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X ^ p - X : F[X]) hinj ?_ ?_
  · exact FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt h0
  · rintro (_ | a)
    · simp only [Option.elim, eval_sub, eval_pow, eval_X, hc, sub_self]
    · simp only [Option.elim, eval_sub, eval_pow, eval_X]
      have h1 := map_pow (ZMod.castHom (dvd_refl p) F) a p
      rw [ZMod.pow_card, ZMod.castHom_apply] at h1
      rw [← h1, sub_self]
  · rw [FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt, Fintype.card_option, ZMod.card]
    omega

variable [CharP R p]

/-- **Theorem 6.7.4, Case 2, Step 3.** Let `E^p = E`, `E(R) ⊆ 𝔪_R`, let each element of `R` be a constant of `k` modulo `𝔪_R`, and let `E ξ = u ξ` with `ξ ≠ 0` in a domain. Then `u ≡ a` modulo `𝔪_R` for some `a ∈ F_p`. -/
theorem exists_sub_cast_mem_maximalIdeal [IsDomain R] (hE : E.toLinearMap ^ p = E.toLinearMap)
    (hres : ∀ f : R, ∃ c : k, f - algebraMap k R c ∈ maximalIdeal R)
    (hER : ∀ f, E f ∈ maximalIdeal R) {ξ u : R} (hξ0 : ξ ≠ 0) (hu : E ξ = u * ξ) :
    ∃ a : ZMod p, u - (ZMod.cast a : R) ∈ maximalIdeal R := by
  let P : ℕ → R := fun n => Nat.rec 1 (fun _ q => E q + u * q) n
  have hP0 : P 0 = 1 := rfl
  have hPs : ∀ n, P (n + 1) = E (P n) + u * P n := fun n => rfl
  have hEn : ∀ n : ℕ, (E.toLinearMap ^ n) ξ = P n * ξ := by
    intro n
    induction n with
    | zero => rw [pow_zero, Module.End.one_apply, hP0, one_mul]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hPs]
      change E (P n * ξ) = _
      rw [E.leibniz, hu, smul_eq_mul, smul_eq_mul]
      ring
  have hPm : ∀ n : ℕ, P n - u ^ n ∈ maximalIdeal R := by
    intro n
    induction n with
    | zero => rw [hP0, pow_zero, sub_self]; exact zero_mem _
    | succ n ih =>
      have h1 : P (n + 1) - u ^ (n + 1) = E (P n) + u * (P n - u ^ n) := by
        rw [hPs, pow_succ]
        ring
      rw [h1]
      exact add_mem (hER _) ((maximalIdeal R).mul_mem_left u ih)
  have hPp : P p = u := by
    have h1 := hEn p
    rw [hE] at h1
    have h2 : (P p - u) * ξ = 0 := by
      rw [sub_mul, ← h1]
      change E ξ - u * ξ = 0
      rw [hu, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hξ0)
  have hup : u ^ p - u ∈ maximalIdeal R := by
    have h1 := (maximalIdeal R).neg_mem (hPm p)
    rwa [hPp, neg_sub] at h1
  obtain ⟨c, hc⟩ := hres u
  have hcp : algebraMap k R (c ^ p - c) ∈ maximalIdeal R := by
    have h1 : algebraMap k R (c ^ p - c) =
        (u ^ p - u) - (u - algebraMap k R c) ^ p + (u - algebraMap k R c) := by
      rw [sub_pow_char, map_sub, map_pow]
      ring
    rw [h1]
    exact add_mem (sub_mem hup (Ideal.pow_mem_of_mem _ hc p hp.out.pos)) hc
  have hcp' : c ^ p = c := by
    by_contra hne
    have hunit : IsUnit (algebraMap k R (c ^ p - c)) :=
      (Ne.isUnit (sub_ne_zero.mpr hne)).map (algebraMap k R)
    exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hcp)) hunit
  have : CharP k p := ⟨fun n => by
    rw [← (algebraMap k R).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff R p]⟩
  obtain ⟨a, ha⟩ := exists_zmod_cast_eq_of_pow_eq_self hcp'
  refine ⟨a, ?_⟩
  have h1 : (ZMod.cast a : R) = algebraMap k R c := by
    rw [← ha, ZMod.cast_eq_val, ZMod.cast_eq_val, map_natCast]
  rw [h1]
  exact hc

/-- **Theorem 6.7.4, Case 2, Step 4.** Let `E(R) ⊆ 𝔪_R`, let `E ξ = u ξ`, and let `u ≡ a` modulo `𝔪_R` with `a ∈ F_p`. Then the eigenvector `ξ' = e_a(ξ)` is `ξ w` with `w` a unit. -/
theorem exists_isUnit_gradingProj_eq_mul (hER : ∀ f, E f ∈ maximalIdeal R) {ξ u : R}
    (hu : E ξ = u * ξ) {a : ZMod p} (ha : u - (ZMod.cast a : R) ∈ maximalIdeal R) :
    ∃ w : R, IsUnit w ∧ gradingProj E a ξ = ξ * w := by
  have hI : ∀ x ∈ Ideal.span {ξ} * maximalIdeal R, E x ∈ Ideal.span {ξ} * maximalIdeal R := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    rw [E.leibniz, hu, smul_eq_mul, smul_eq_mul]
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨E z + z * u, add_mem (hER z) ((maximalIdeal R).mul_mem_right u hz), by ring⟩
  have hf : E ξ - (ZMod.cast a : R) * ξ ∈ Ideal.span {ξ} * maximalIdeal R :=
    Ideal.mem_span_singleton_mul.mpr ⟨u - ZMod.cast a, ha, by rw [hu]; ring⟩
  obtain ⟨z, hz, hz'⟩ :=
    Ideal.mem_span_singleton_mul.mp (T3StepRankOne.gradingProj_sub_mem E hI a hf)
  exact ⟨1 + z, isUnit_one_add_of_mem hz, by linear_combination -hz'⟩

omit [IsLocalRing R] in
/-- The projections `e_i` map an ideal that is stable under `E` into itself. -/
theorem gradingProj_mem_of_mem {I : Ideal R} (hI : ∀ a ∈ I, E a ∈ I) (i : ZMod p) {f : R}
    (hf : f ∈ I) : gradingProj E i f ∈ I := by
  have h1 := T3StepRankOne.gradingProj_sub_mem E hI i (I.sub_mem (hI f hf) (I.mul_mem_left _ hf))
  have h2 := I.add_mem h1 hf
  rwa [sub_add_cancel] at h2

/-- **Theorem 6.7.4, Case 2, Step 5.** Let `E^p = E` and `E(𝔪_R) ⊆ 𝔪_R`, let `𝔪_R` be spanned by `t` and the `ξ'_i`, and let `t ∉ (ξ') + 𝔪_R^2`. Then there are `a_0 ∈ F_p` and an eigenvector `t'` with `E t' = a_0 t'` such that `𝔪_R` is spanned by `t'` and the `ξ'_i`. -/
theorem exists_weightSpace_span_eq (hE : E.toLinearMap ^ p = E.toLinearMap)
    (hEm : ∀ f ∈ maximalIdeal R, E f ∈ maximalIdeal R) {ι : Type*} (ξ : ι → R) (t : R)
    (hm : maximalIdeal R = Ideal.span (insert t (Set.range ξ)))
    (ht : t ∉ Ideal.span (Set.range ξ) ⊔ maximalIdeal R ^ 2) :
    ∃ a₀ : ZMod p, ∃ t' : R, t' ∈ weightSpace E a₀ ∧
      maximalIdeal R = Ideal.span (insert t' (Set.range ξ)) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ZMod p,
      gradingProj E a₀ t ∉ Ideal.span (Set.range ξ) ⊔ maximalIdeal R ^ 2 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h1 := (Ideal.span (Set.range ξ) ⊔ maximalIdeal R ^ 2).sum_mem
      (t := Finset.univ) fun a _ => h a
    rw [sum_gradingProj_apply] at h1
    exact ht h1
  have htm : t ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hξm : ∀ i, ξ i ∈ maximalIdeal R := fun i => by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have ht'm : gradingProj E a₀ t ∈ maximalIdeal R := gradingProj_mem_of_mem E hEm a₀ htm
  refine ⟨a₀, gradingProj E a₀ t, gradingProj_mem E hE a₀ t, le_antisymm ?_ ?_⟩
  · have ht'm' : gradingProj E a₀ t ∈ Ideal.span (insert t (Set.range ξ)) := by
      rw [← hm]
      exact ht'm
    obtain ⟨c, z, hz, hcz⟩ := Ideal.mem_span_insert.mp ht'm'
    have hc : IsUnit c := by
      by_contra hc
      have hcm : c ∈ maximalIdeal R := (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hc)
      apply ha₀
      rw [hcz]
      refine add_mem (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left hz)
      rw [pow_two]
      exact Ideal.mul_mem_mul hcm htm
    obtain ⟨c', hc'⟩ := hc.exists_left_inv
    have htmem : t ∈ Ideal.span (insert (gradingProj E a₀ t) (Set.range ξ)) := by
      have h1 : c' * gradingProj E a₀ t - c' * z = t := by
        linear_combination c' * hcz + t * hc'
      have hmem : c' * gradingProj E a₀ t - c' * z ∈
          Ideal.span (insert (gradingProj E a₀ t) (Set.range ξ)) :=
        Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.span_mono (Set.subset_insert _ _) hz))
      rwa [h1] at hmem
    rw [hm, Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · exact htmem
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · exact ht'm
    · exact hξm i

omit [IsLocalRing R] [CharP R p] in
/-- Multiplying each generator by a unit does not change the ideal. -/
theorem span_range_mul_eq {ι : Type*} (ξ w : ι → R) (hw : ∀ i, IsUnit (w i)) :
    Ideal.span (Set.range fun i => ξ i * w i) = Ideal.span (Set.range ξ) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := (hw i).exists_right_inv
    have h1 : ξ i = ξ i * w i * v := by rw [mul_assoc, hv, mul_one]
    rw [h1]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

omit [IsLocalRing R] [CharP R p] in
theorem span_insert_range_mul_eq {ι : Type*} (t : R) (ξ w : ι → R) (hw : ∀ i, IsUnit (w i)) :
    Ideal.span (insert t (Set.range fun i => ξ i * w i)) = Ideal.span (insert t (Set.range ξ)) := by
  rw [Ideal.span_insert, Ideal.span_insert, span_range_mul_eq ξ w hw]

omit [IsLocalRing R] in
/-- **Theorem 6.7.4, Case 2, Step 6.** If `E y = a y` and `E y_1 = y_1`, then `E (y y_1^((-a).val)) = 0`. -/
theorem apply_mul_pow_val_neg_eq_zero {y y₁ : R} {a : ZMod p} (hy : y ∈ weightSpace E a)
    (hy₁ : y₁ ∈ weightSpace E (1 : ZMod p)) : E (y * y₁ ^ (-a).val) = 0 := by
  have h := mul_mem_weightSpace E hy (T3StepRankOne.pow_mem_weightSpace hy₁ (-a).val)
  rw [show a + ((-a).val : ZMod p) * 1 = 0 by rw [ZMod.natCast_zmod_val, mul_one, add_neg_cancel],
    mem_weightSpace, ZMod.cast_zero, zero_mul] at h
  exact h

omit [IsLocalRing R] hp in
/-- In characteristic `p`, `E (y^p) = 0`. -/
theorem apply_pow_char_eq_zero (y : R) : E (y ^ p) = 0 := by
  rw [E.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- **The monomials `x_i` of Case 2, Step 6.** For eigenvectors `y_i` with weights `a_i` and an index `i_1`, the monomial `x_(i_1) = y_(i_1)^p` and `x_i = y_i y_(i_1)^((-a_i).val)` for `i ≠ i_1`. -/
def caseTwoMonomial {ι : Type*} [DecidableEq ι] (y : ι → R) (a : ι → ZMod p) (i₁ i : ι) : R :=
  if i = i₁ then y i₁ ^ p else y i * y i₁ ^ (-a i).val

omit [IsLocalRing R] in
/-- **Theorem 6.7.4, Case 2, Step 6.** If `E y_i = a_i y_i` and `a_(i_1) = 1`, then each monomial `x_i` is in the kernel of `E`. -/
theorem apply_caseTwoMonomial_eq_zero {ι : Type*} [DecidableEq ι] {y : ι → R} {a : ι → ZMod p}
    (hy : ∀ i, y i ∈ weightSpace E (a i)) {i₁ : ι} (h1 : a i₁ = 1) (i : ι) :
    E (caseTwoMonomial y a i₁ i) = 0 := by
  unfold caseTwoMonomial
  split_ifs with hi
  · exact apply_pow_char_eq_zero E _
  · exact apply_mul_pow_val_neg_eq_zero E (hy i) (by rw [← h1]; exact hy i₁)

end CaseTwo

/-! ### The values of the monomials of Case 2 -/

section Values

/-- **Theorem 6.7.4, Case 2, Step 6, the values.** Let `w_i` be linearly independent over `ℤ`, let `i_1` be an index, let `q ≠ 0` and let `n_i ∈ ℤ`. Then the elements `w'_(i_1) = q w_(i_1)` and `w'_i = w_i + n_i w_(i_1)` for `i ≠ i_1` are linearly independent over `ℤ`. With `q = p` and `n_i = (-a_i).val` these are the values of the monomials `x_i` of `caseTwoMonomial`. -/
theorem linearIndependent_caseTwoValues {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] {w : ι → M} (hw : LinearIndependent ℤ w) (i₁ : ι) (n : ι → ℤ) {q : ℤ}
    (hq : q ≠ 0) :
    LinearIndependent ℤ fun i => if i = i₁ then q • w i₁ else w i + n i • w i₁ := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set s := univ.erase i₁
  have key : ∑ i, g i • (if i = i₁ then q • w i₁ else w i + n i • w i₁) =
      (g i₁ * q + ∑ i ∈ s, g i * n i) • w i₁ + ∑ i ∈ s, g i • w i := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i₁), ite_eq_left rfl]
    have h1 : ∑ i ∈ s, g i • (if i = i₁ then q • w i₁ else w i + n i • w i₁) =
        ∑ i ∈ s, (g i • w i + (g i * n i) • w i₁) :=
      sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi), smul_add, mul_smul]
    rw [h1, sum_add_distrib, ← sum_smul, add_smul, mul_smul]
    abel
  obtain ⟨h, hh_ne, hh_eq⟩ : ∃ h : ι → ℤ, (∀ i, i ≠ i₁ → h i = g i) ∧
      h i₁ = g i₁ * q + ∑ j ∈ s, g j * n j :=
    ⟨fun i => if i = i₁ then g i₁ * q + ∑ j ∈ s, g j * n j else g i, fun i hi => ite_eq_right hi,
      ite_eq_left rfl⟩
  have hsum : ∑ i, h i • w i = 0 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i₁)]
    have h1 : ∑ i ∈ s, h i • w i = ∑ i ∈ s, g i • w i :=
      sum_congr rfl fun i hi => by rw [hh_ne i (ne_of_mem_erase hi)]
    rw [h1, hh_eq, ← key, hg]
  have hz := hw h hsum
  have hne : ∀ i, i ≠ i₁ → g i = 0 := fun i hi => by
    rw [← hh_ne i hi]
    exact hz i
  have hs0 : ∑ j ∈ s, g j * n j = 0 :=
    sum_eq_zero fun j hj => by rw [hne j (ne_of_mem_erase hj), zero_mul]
  have h1 : g i₁ = 0 := by
    have := hz i₁
    rw [hh_eq, hs0, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hq
  intro i
  rcases eq_or_ne i i₁ with rfl | hi
  · exact h1
  · exact hne i hi

end Values

/-! ### The normal forms in terms of `J_R(D)` -/

section NormalForm

open Submodule T3LogDerivationModule

open scoped Pointwise

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)

/-- **The restriction of a derivation.** A derivation of `K` that maps `R` into `R` is a derivation of `R`. -/
def restrictDerivation (D : Derivation k K K) (hD : ∀ f ∈ R, D f ∈ R) : Derivation k R R :=
  Derivation.mk'
    { toFun := fun f => ⟨D f, hD f f.2⟩
      map_add' := fun f g => Subtype.ext (D.map_add f g)
      map_smul' := fun c f => Subtype.ext (D.map_smul c (f : K)) }
    fun a b => Subtype.ext (by
      change D ((a : K) * b) = (a : K) * D b + (b : K) * D a
      rw [D.leibniz, smul_eq_mul, smul_eq_mul])

@[simp]
theorem restrictDerivation_apply (D : Derivation k K K) (hD : ∀ f ∈ R, D f ∈ R) (f : R) :
    (restrictDerivation R D hD f : K) = D f :=
  rfl

/-- If `J_R(D) = R`, then each generator `D t` and `D(x j)/x j` of `J_R(D)` is in `R`. -/
theorem exists_eq_logGen_of_logModule_eq {D : Derivation k K K} {ι : Type*} {x : ι → K} {t : K}
    (hJ : logModule R D x t = span R {1}) (o : Option ι) :
    ∃ r : R, (r : K) = logGen D x t o := by
  have h1 : logGen D x t o ∈ span R {(1 : K)} := by
    rw [← hJ]
    exact subset_span ⟨o, rfl⟩
  obtain ⟨a, ha⟩ := mem_span_singleton.mp h1
  refine ⟨a, ?_⟩
  rw [← ha]
  change (a : K) = (a : K) * 1
  rw [mul_one]

/-- **Theorem 6.7.4, Case 1, Step 1.** If `D(t) ≠ 0` generates `J_R(D)`, then `E = D/D(t)` has `J_R(E) = R` and `E t = 1`. -/
theorem caseOne_normalForm (D : Derivation k K K) {ι : Type*} (x : ι → K) (t : K)
    (hJ : logModule R D x t = span R {D t}) (ht0 : D t ≠ 0) :
    logModule R ((D t)⁻¹ • D) x t = span R {1} ∧ ((D t)⁻¹ • D) t = 1 :=
  ⟨logModule_inv_smul_eq R D x t (D t) ht0 hJ, by
    rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ ht0]⟩

/-- **Theorem 6.7.4, Case 2, Step 1.** If `D(ξ_1)/ξ_1` generates `J_R(D)`, with `ξ_1 ≠ 0` and `D(ξ_1) ≠ 0`, then `E = (ξ_1/D(ξ_1)) D` has `J_R(E) = R` and `E ξ_1 = ξ_1`. -/
theorem caseTwo_normalForm (D : Derivation k K K) {ι : Type*} (x : ι → K) (t : K) {i₁ : ι}
    (hx : x i₁ ≠ 0) (hD : D (x i₁) ≠ 0) (hJ : logModule R D x t = span R {D (x i₁) / x i₁}) :
    logModule R ((x i₁ / D (x i₁)) • D) x t = span R {1} ∧
      ((x i₁ / D (x i₁)) • D) (x i₁) = x i₁ := by
  refine ⟨?_, by rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hD]⟩
  have h1 := logModule_inv_smul_eq R D x t (D (x i₁) / x i₁) (div_ne_zero hD hx) hJ
  rwa [inv_div] at h1

/-- **Theorem 6.7.4, Case 2, Step 1.** Let `f ≠ 0` with `J_R(f D) = R`, and assume that `D(t)` does not generate `J_R(D)`. Then `(f D)(t)` is in the maximal ideal of `R`. -/
theorem caseTwo_apply_mem_maximalIdeal [IsLocalRing R] (D : Derivation k K K) {ι : Type*}
    (x : ι → K) (t : K) {f : K} (hf : f ≠ 0) (hJ1 : logModule R (f • D) x t = span R {1})
    (hnot : logModule R D x t ≠ span R {D t}) :
    ∃ b ∈ maximalIdeal R, (b : K) = (f • D) t := by
  obtain ⟨b, hb⟩ := exists_eq_logGen_of_logModule_eq R hJ1 none
  refine ⟨b, ?_, hb⟩
  by_contra hbm
  have hu : IsUnit b := by
    by_contra h
    exact hbm ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  apply hnot
  have hD : D = f⁻¹ • (f • D) := (inv_smul_smul₀ hf D).symm
  have e1 : D t = b • f⁻¹ := by
    change D t = (b : K) * f⁻¹
    change (b : K) = (f • D) t at hb
    rw [hb, Derivation.smul_apply, smul_eq_mul]
    field_simp
  conv_lhs => rw [hD]
  rw [logModule_smul, hJ1, ← span_smul, Set.smul_set_singleton, smul_eq_mul, mul_one, e1,
    span_singleton_smul_eq hu]

end NormalForm

end T3StepDerivationAlgebra

end Singularity
