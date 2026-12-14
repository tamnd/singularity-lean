/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.LinearPart
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Case (iii) of the tie point does not occur for a `p`-closed field

This file proves the algebraic core of note 46, Theorem 3.1 (the item (O2) of note 43): case (iii) of note 37, Theorem 4.2, does not occur for a `p`-closed field, for each prime `p ≥ 5`.

In note 46, Theorem 3.1, the transform `H` at the tie point is `p`-closed with `H ^ p = g H`, and it gives a map `Λ` on the conormal module `I / I ^ 2` of the line `ℓ`. This module is free of rank `3` over `A / I = k[[s]]`. So `Λ ^ p = ḡ Λ` with `ḡ ∈ k[[s]]` (step (2), and `linearPart_pow` in `Singularity/General/G5DegreeP/LinearPart.lean`). The characteristic polynomial of `Λ` is `(T - 3 s) (T ^ 2 + 5 s T + B s + 6 s ^ 2)` with `B = -(4/3) t₂ - 2 t₃` (step (3), with the fix F2 of the referee report 46a: the quadratic factor is `χ_{A_s}(T) / T`). Step (4) is this: the eigenvalues `ν` of `Λ` have `ν ^ p = ḡ ν`, so the nonzero eigenvalues are `𝔽_p^*` multiples of `3 s`, and then `λ₁ λ₂ ∈ 𝔽_p s ^ 2`. This is not possible if `λ₁ λ₂ = B s + 6 s ^ 2` with `B ≠ 0`.

This file proves step (4) and the claim `B ≠ 0` of note 43, Theorem 5.2, step (3). The fix F1 of the referee report 46a for step (1) (a linear part of rank at least `2` is not the linear part of `h D''` with `h ∈ m`) is `not_exists_smul_of_two_le_finrank_range` in `Singularity/General/G5DegreeP/LinearPart.lean`. Steps (1) to (3) themselves (the tie field `H`, its linear part and the matrix of `Λ`) use the explicit form of the tie field of note 43, Proposition 5.1, which is not formalized. They are hypotheses here.

* Target: G5.2 (sub-target of G5).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 5 (The degree p step).
* Status: proved. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 46, Theorem 3.1; note 43, Theorem 5.2, step (3); referee report 46a, Sections 6.1 and 6.2; tracking issue #1236.

## Main results

* `mul_ne_of_pow_eq_mul`: the arithmetic of step (4). Let `ι : k → Ω` be a map of fields of characteristic `p ≠ 3`, let `s ∈ Ω` not be in the image of `ι`, and let `B ≠ 0`. If `(3 s) ^ p = g (3 s)` and `λᵢ ^ p = g λᵢ`, then `λ₁ λ₂ ≠ B s + 6 s ^ 2`.
* `caseThree_B_ne_zero`: `B = -(4/3) t₂ - 2 t₃ ≠ 0` if `p ≠ 2, 3`, `t₂ ≠ 0` and `4 t₂ ^ 2 + 9 t₂ t₃ + 9 t₃ ^ 2 = 0`.
* `false_of_isRoot_charpoly_of_dvd_charpoly`, `false_of_charpoly_eq`: step (4). An endomorphism `Λ` of a free module of finite rank over `k[[s]]` with `Λ ^ p = g Λ` does not have the characteristic polynomial `(T - 3 s) (T ^ 2 + 5 s T + B s + 6 s ^ 2)` with `B ≠ 0`.
* `caseThree_false`: the same with `B = -(4/3) t₂ - 2 t₃` from the case (iii) data, for `p ≠ 2, 3`.

## References

* Note 46, Theorem 3.1; note 43, Theorem 5.2; referee report 46a, Section 6.
-/

open Polynomial

namespace Singularity.General.G5DegreeP

/-- A prime `q ≠ p` is not zero in a ring of characteristic `p`. -/
theorem natCast_ne_zero_of_prime {K : Type*} [Field K] {p q : ℕ} [hp : Fact p.Prime] [CharP K p]
    (hq : q.Prime) (hqp : p ≠ q) : (q : K) ≠ 0 := fun h =>
  hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 ((CharP.cast_eq_zero_iff K p q).1 h))

/-- **The arithmetic of note 46, Theorem 3.1, step (4).** Let `ι : k → Ω` be a map of fields, where `k` has characteristic `p` and `p ≠ 3`. Let `s ∈ Ω` not be in the image of `ι` (in the note, `s` is the parameter of `k[[s]]`), let `B ∈ k` be nonzero, and let `g, λ₁, λ₂ ∈ Ω` with `(3 s) ^ p = g (3 s)`, `λ₁ ^ p = g λ₁` and `λ₂ ^ p = g λ₂`. Then `λ₁ λ₂ ≠ B s + 6 s ^ 2`. The proof: `λᵢ = aᵢ (3 s)` with `aᵢ ∈ 𝔽_p`, so `λ₁ λ₂ = B s + 6 s ^ 2` gives `(9 a₁ a₂ - 6) s = B`. Then `B = 0`, or `s` is in the image of `ι`. -/
theorem mul_ne_of_pow_eq_mul {k Ω : Type*} [Field k] [Field Ω] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] (hp3 : p ≠ 3) (ι : k →+* Ω) {s g l₁ l₂ : Ω} (hs : s ∉ Set.range ι) {B : k}
    (hB : B ≠ 0) (h3 : (3 * s) ^ p = g * (3 * s)) (h₁ : l₁ ^ p = g * l₁)
    (h₂ : l₂ ^ p = g * l₂) : l₁ * l₂ ≠ ι B * s + 6 * s ^ 2 := by
  have := charP_of_injective_ringHom ι.injective p
  have hs0 : s ≠ 0 := fun h => hs ⟨0, by rw [map_zero, h]⟩
  have h30 : (3 : Ω) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_prime (K := Ω) Nat.prime_three hp3
  have hρ0 : 3 * s ≠ 0 := mul_ne_zero h30 hs0
  have hρ : (3 * s) ^ (p - 1) = g := by
    apply mul_right_cancel₀ hρ0
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, h3]
  obtain ⟨a₁, rfl⟩ := exists_zmod_mul_of_pow_eq_mul h₁ hρ hρ0
  obtain ⟨a₂, rfl⟩ := exists_zmod_mul_of_pow_eq_mul h₂ hρ hρ0
  have hcast : ∀ a : ZMod p, (ZMod.cast a : Ω) = ι (a.val : k) := fun a => by
    rw [ZMod.cast_eq_val, map_natCast]
  intro h
  rw [hcast, hcast] at h
  have key : ι (9 * (a₁.val : k) * a₂.val - 6) * s = ι B := by
    apply mul_right_cancel₀ hs0
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination h
  by_cases he : (9 * (a₁.val : k) * a₂.val - 6) = 0
  · rw [he, map_zero, zero_mul] at key
    exact hB (ι.injective (key.symm.trans (map_zero ι).symm))
  · exact hs ⟨B / (9 * (a₁.val : k) * a₂.val - 6), by
      rw [map_div₀, ← key, mul_div_cancel_left₀ _ ((map_ne_zero ι).2 he)]⟩

/-- **`B ≠ 0` in case (iii)** (note 43, Theorem 5.2, step (3)). Let `k` have characteristic `p` with `p ≠ 2, 3`, and let `t₂ ≠ 0` and `4 t₂ ^ 2 + 9 t₂ t₃ + 9 t₃ ^ 2 = 0`. Then `B = -(4/3) t₂ - 2 t₃ ≠ 0`. If `B = 0`, then `3 t₃ = -2 t₂`, and `4 t₂ ^ 2 + 9 t₂ t₃ + 9 t₃ ^ 2 = 2 t₂ ^ 2 ≠ 0`. -/
theorem caseThree_B_ne_zero {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {t₂ t₃ : k} (ht₂ : t₂ ≠ 0) (hq : 4 * t₂ ^ 2 + 9 * t₂ * t₃ + 9 * t₃ ^ 2 = 0) :
    -(4 / 3) * t₂ - 2 * t₃ ≠ 0 := by
  intro hB
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_prime (K := k) Nat.prime_two hp2
  have h3 : (3 : k) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_prime (K := k) Nat.prime_three hp3
  have e : (3 : k) * (4 / 3) = 4 := mul_div_cancel₀ 4 h3
  have h6 : (2 : k) * (2 * t₂ + 3 * t₃) = 0 := by linear_combination -3 * hB - t₂ * e
  have h23 : 2 * t₂ + 3 * t₃ = 0 := (mul_eq_zero.1 h6).resolve_left h2
  have hsq : (2 : k) * t₂ ^ 2 = 0 := by linear_combination hq - (t₂ + 3 * t₃) * h23
  exact ht₂ (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hsq).resolve_left h2))

section StepFour

variable {k V : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [AddCommGroup V]
  [Module (PowerSeries k) V] [Module.Free (PowerSeries k) V] [Module.Finite (PowerSeries k) V]

/-- The quadratic factor `T ^ 2 + 5 s T + B s + 6 s ^ 2` of the characteristic polynomial of `Λ` in note 46, Theorem 3.1, step (3). It is `χ_{A_s}(T) / T`, where `A_s = diag(t + s κ) C_K` (referee report 46a, fix F2). -/
noncomputable def caseThreeQuadratic (B : k) : (PowerSeries k)[X] :=
  X ^ 2 + C (5 * PowerSeries.X) * X +
    C (PowerSeries.C B * PowerSeries.X + 6 * PowerSeries.X ^ 2)

/-- Step (4) over an algebraically closed field `Ω` that contains `k[[s]]`. -/
theorem false_of_isRoot_charpoly_of_dvd_charpoly_aux (hp3 : p ≠ 3) (Ω : Type*) [Field Ω]
    [IsAlgClosed Ω] [Algebra (PowerSeries k) Ω]
    (hφ : Function.Injective (algebraMap (PowerSeries k) Ω)) {Λ : Module.End (PowerSeries k) V}
    {g : PowerSeries k} (hΛ : Λ ^ p = g • Λ) {B : k} (hB : B ≠ 0)
    (h3 : Λ.charpoly.IsRoot (3 * PowerSeries.X)) (hq : caseThreeQuadratic B ∣ Λ.charpoly) :
    False := by
  set φ := algebraMap (PowerSeries k) Ω with hφdef
  set s := φ PowerSeries.X with hsdef
  let ι : k →+* Ω := φ.comp PowerSeries.C
  have hs : s ∉ Set.range ι := by
    rintro ⟨a, ha⟩
    have := congrArg (PowerSeries.coeff 1) (hφ ha)
    rw [PowerSeries.coeff_C, PowerSeries.coeff_one_X] at this
    simp at this
  have h3' : (Λ.charpoly.map φ).IsRoot (3 * s) := by
    have := h3.map (f := φ)
    rwa [map_mul, map_ofNat] at this
  set b := φ (5 * PowerSeries.X) with hb
  set c := φ (PowerSeries.C B * PowerSeries.X + 6 * PowerSeries.X ^ 2) with hc
  have hqm : (caseThreeQuadratic B).map φ = C 1 * X ^ 2 + C b * X + C c := by
    rw [hb, hc]
    simp only [caseThreeQuadratic, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, C_1, one_mul]
  have hdeg : (C 1 * X ^ 2 + C b * X + C c : Polynomial Ω).degree ≠ 0 := by
    rw [degree_quadratic one_ne_zero]
    decide
  obtain ⟨l₁, hl₁⟩ := IsAlgClosed.exists_root _ hdeg
  have e1 : l₁ ^ 2 + b * l₁ + c = 0 := by
    simpa [IsRoot] using hl₁
  have hl₂ : (C 1 * X ^ 2 + C b * X + C c : Polynomial Ω).IsRoot (-b - l₁) := by
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination e1
  have hdvd := Polynomial.map_dvd φ hq
  rw [hqm] at hdvd
  refine mul_ne_of_pow_eq_mul hp3 ι hs hB (pow_eq_mul_of_isRoot_charpoly hΛ h3')
    (pow_eq_mul_of_isRoot_charpoly hΛ (hl₁.dvd hdvd))
    (pow_eq_mul_of_isRoot_charpoly hΛ (hl₂.dvd hdvd)) ?_
  have hc' : c = ι B * s + 6 * s ^ 2 := by
    simp only [hc, ι, hsdef, RingHom.comp_apply, map_add, map_mul, map_pow, map_ofNat]
  rw [← hc']
  linear_combination -e1

/-- **Note 46, Theorem 3.1, step (4).** Let `k` be a field of characteristic `p` with `p ≠ 3`, and let `Λ` be an endomorphism of a free module of finite rank over `k[[s]]` with `Λ ^ p = g Λ` for some `g ∈ k[[s]]`. Let `B ∈ k` be nonzero. Then the characteristic polynomial of `Λ` does not have both the root `3 s` and the factor `T ^ 2 + 5 s T + B s + 6 s ^ 2`. Over an algebraic closure `Ω` of `k((s))`, the eigenvalues `ν` of `Λ` have `ν ^ p = g ν` (`pow_eq_mul_of_isRoot_charpoly`). The roots `λ₁, λ₂` of the quadratic factor have `λ₁ λ₂ = B s + 6 s ^ 2`, and `mul_ne_of_pow_eq_mul` shows that this is not possible. -/
theorem false_of_isRoot_charpoly_of_dvd_charpoly (hp3 : p ≠ 3) {Λ : Module.End (PowerSeries k) V}
    {g : PowerSeries k} (hΛ : Λ ^ p = g • Λ) {B : k} (hB : B ≠ 0)
    (h3 : Λ.charpoly.IsRoot (3 * PowerSeries.X)) (hq : caseThreeQuadratic B ∣ Λ.charpoly) :
    False := by
  let F := FractionRing (PowerSeries k)
  let Ω := AlgebraicClosure F
  let _ : Algebra (PowerSeries k) Ω :=
    ((algebraMap F Ω).comp (algebraMap (PowerSeries k) F)).toAlgebra
  have hinj : Function.Injective ((algebraMap F Ω).comp (algebraMap (PowerSeries k) F)) :=
    (algebraMap F Ω).injective.comp (IsFractionRing.injective (PowerSeries k) F)
  exact false_of_isRoot_charpoly_of_dvd_charpoly_aux hp3 Ω hinj hΛ hB h3 hq

/-- **Note 46, Theorem 3.1, step (4), with the characteristic polynomial of step (3).** Let `k` have characteristic `p ≠ 3`, and let `Λ` be an endomorphism of a free module of finite rank over `k[[s]]` with `Λ ^ p = g Λ`. Then the characteristic polynomial of `Λ` is not `(T - 3 s) (T ^ 2 + 5 s T + B s + 6 s ^ 2)` for a nonzero `B ∈ k`. -/
theorem false_of_charpoly_eq (hp3 : p ≠ 3) {Λ : Module.End (PowerSeries k) V} {g : PowerSeries k}
    (hΛ : Λ ^ p = g • Λ) {B : k} (hB : B ≠ 0)
    (hchar : Λ.charpoly = (X - C (3 * PowerSeries.X)) * caseThreeQuadratic B) : False :=
  false_of_isRoot_charpoly_of_dvd_charpoly hp3 hΛ hB
    (hchar ▸ root_mul_right_of_isRoot _ (root_X_sub_C.2 rfl)) (Dvd.intro_left _ hchar.symm)

/-- **Note 46, Theorem 3.1, for each prime `p ≥ 5`** (the algebraic part, steps (3) and (4)). Let `k` have characteristic `p` with `p ≠ 2, 3`, and let `t₂, t₃ ∈ k` be the case (iii) data: `t₂ ≠ 0` and `4 t₂ ^ 2 + 9 t₂ t₃ + 9 t₃ ^ 2 = 0`. Let `B = -(4/3) t₂ - 2 t₃`. Let `Λ` be an endomorphism of a free module of finite rank over `k[[s]]` with `Λ ^ p = g Λ` (step (2)). Then the characteristic polynomial of `Λ` is not `(T - 3 s) (T ^ 2 + 5 s T + B s + 6 s ^ 2)` (step (3)). So a `p`-closed field does not give case (iii). -/
theorem caseThree_false (hp2 : p ≠ 2) (hp3 : p ≠ 3) {t₂ t₃ : k} (ht₂ : t₂ ≠ 0)
    (hq : 4 * t₂ ^ 2 + 9 * t₂ * t₃ + 9 * t₃ ^ 2 = 0) {Λ : Module.End (PowerSeries k) V}
    {g : PowerSeries k} (hΛ : Λ ^ p = g • Λ)
    (hchar : Λ.charpoly =
      (X - C (3 * PowerSeries.X)) * caseThreeQuadratic (-(4 / 3) * t₂ - 2 * t₃)) : False :=
  false_of_charpoly_eq hp3 hΛ (caseThree_B_ne_zero hp2 hp3 ht₂ hq) hchar

end StepFour

end Singularity.General.G5DegreeP
