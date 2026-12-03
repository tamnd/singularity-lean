/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3StepRankOneDerivation
import Singularity.Algebra.DerivationGradings

/-!
# The two normal forms of a derivation, for the step by a `p`-th root of rank one

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B9.1. The box asks for (UP_1), that is `Singularity.StepByPthRootProblem p 1` of `Singularity/Valuation/StepByPthRoot.lean`. The handbook proves it with derivations and the normal form of Giraud (Volume 9, Section 7.7, which restates Section 6.13). This file proves the algebra of the two normal forms of Theorem 7.7.7 (Theorem 6.13.3): case (R), where the generator `E` sends a coordinate `x` to a unit, and case (N), where `E` vanishes at the closed point but its linear part is not nilpotent.

## Main results

* `smul_pow_apply`, `apply_eq_zero_of_pow_mul_eq_one`, `smul_pow_eq_self`: if `E^p = κ E`, `E κ = 0` and `γ ^ (p - 1) κ = 1`, then `E γ = 0` and `E_1 = γ E` satisfies `E_1^p = E_1`. This is Theorem 7.7.7, part 2 (Theorem 6.13.3, part 2), after the choice of `γ`.
* `gradingProj_sub_mem`: if `E^p = E`, `E(I) ⊆ I` and `E f - λ f ∈ I`, then the eigenprojection `y = P_λ(E) f` satisfies `y - f ∈ I`. With `I = 𝔪²`, this is the claim of Theorem 7.7.7, part 2, that `y_r` and `f_r` have the same class in `𝔪/𝔪²`.
* `apply_pow_mul_pow_eq_zero`: if `y_1, y_2` are eigenvectors of `E` with eigenvalues `λ_1, λ_2`, `n_1 ≡ λ_2` and `n_2 ≡ -λ_1`, then `E (y_1 ^ n_1 y_2 ^ n_2) = 0`.
* `isGoodElement_iff_monomial`: in the analytic regime with `m = 1`, `c` is good if and only if the monomial `M = y_1 ^ n_1 y_2 ^ n_2` is good, when `M` is not a `p`-th power. This is the claim `F^p(M) = F^p(c)` of Theorem 7.7.7, part 2.
* `exists_apply_eq_zero_of_isUnit`: if `u E x = 1` and `(u E)^p = 0` on a subalgebra `B`, then each `y_0 ∈ B` is `y + x z` with `y, z ∈ B` and `E y = 0`. This is the truncated Taylor formula of Theorem 7.7.7, part 1 (Theorem 6.13.3, part 1).
* `inv_smul_pow_eq_zero`, `exists_mem_pthPowerAdjoin_of_isUnit`: in the analytic regime with `m = 1`, if `E c = 0` and `E x ≠ 0`, then `((E x)⁻¹ E)^p = 0`, and the element `y` above is in `F^p(c)`. This is Theorem 7.7.7, part 1, the claims `E'^p = 0` and `F^p(y) = F^p(c)`.

## The proof

In case (N), the rule of Leibniz applied to `γ ^ (p - 1) κ = 1` gives `-γ ^ (p - 2) κ E γ = 0`, so `E γ = 0`. Then `(γ E)^n = γ ^ n E^n`, and `(γ E)^p = γ ^ p κ E = γ E`. The eigenprojections and the gradings are those of `Singularity/Algebra/DerivationGradings.lean`. In case (R), the identity `E'^p = κ' E'` of Lemma 7.7.6, part 4, at `x` gives `κ' = E'^(p-1) 1 = 0`. The Taylor formula is `Singularity.exists_taylor_of_mem`.

## The scope of the result

* The ring `R` of Lemma 7.7.6 is a parameter: a subalgebra `B` in case (R), an ideal `I` in case (N). The existence of the unit `γ` with `γ ^ (p - 1) = κ⁻¹` needs the completeness of `k[[ξ, η]]` and is not proved. The facts that `(x, y)` and `(y_1, y_2)` are regular systems of parameters, and that `M` is good (Lemma 6.12.6), are not proved.
* (UP_1) itself is not proved here. The quadratic sequence of Lemma 7.7.5, the normal form of Giraud (the quoted Theorem 7.7.8 and Proposition 7.7.9), and Lemmas 7.7.11 to 7.7.13 and Theorems 7.7.14 and 7.7.15 are not in Lean.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.7 (Lemma 7.7.6 and Theorem 7.7.7) and Section 6.13 (Lemma 6.13.2 and Theorem 6.13.3).
-/

open Module Finset

namespace Singularity

namespace T3StepRankOne

section Ring

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **The powers of `γ E`.** If `E γ = 0`, then `(γ E)^n = γ^n E^n`. -/
theorem smul_pow_apply {E : Derivation R A A} {γ : A} (hγ : E γ = 0) (n : ℕ) (h : A) :
    ((γ • E).toLinearMap ^ n) h = γ ^ n * (E.toLinearMap ^ n) h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    simp only [Derivation.toLinearMap_eq_coe, Derivation.coeFn_coe, Derivation.smul_apply,
      Derivation.leibniz, Derivation.leibniz_pow, hγ, smul_eq_mul, nsmul_eq_mul, mul_zero,
      add_zero]
    ring

variable {p : ℕ} [hp : Fact p.Prime] [CharP A p]

attribute [local instance] charP_moduleEnd

/-- **The unit `γ` is a constant.** Volume 9, Theorem 7.7.7, part 2 (Theorem 6.13.3, part 2), of the handbook, the claim `E(γ) = 0`. If `γ ^ (p - 1) κ = 1` and `E κ = 0`, then `E γ = 0`. -/
theorem apply_eq_zero_of_pow_mul_eq_one {E : Derivation R A A} {γ κ : A}
    (h : γ ^ (p - 1) * κ = 1) (hκ : E κ = 0) : E γ = 0 := by
  have hp2 := hp.out.two_le
  have h0 : E (γ ^ (p - 1) * κ) = 0 := by rw [h, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, Derivation.leibniz_pow, hκ, smul_zero, zero_add, smul_eq_mul,
    nsmul_eq_mul, smul_eq_mul] at h0
  have hcast : ((p - 1 : ℕ) : A) = -1 := by
    rw [Nat.cast_sub hp.out.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  have hpow : γ * γ ^ (p - 1 - 1) = γ ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1 : γ * (κ * (((p - 1 : ℕ) : A) * (γ ^ (p - 1 - 1) * E γ))) = -E γ := by
    calc γ * (κ * (((p - 1 : ℕ) : A) * (γ ^ (p - 1 - 1) * E γ)))
        = ((p - 1 : ℕ) : A) * ((γ * γ ^ (p - 1 - 1)) * κ) * E γ := by ring
      _ = -E γ := by rw [hpow, h, hcast]; ring
  rw [h0, mul_zero] at h1
  exact neg_eq_zero.mp h1.symm

/-- **The normalized generator.** Volume 9, Theorem 7.7.7, part 2 (Theorem 6.13.3, part 2), of the handbook, the identity `E_1^p = E_1`. Let `E^p = κ E`, `E κ = 0` and `γ ^ (p - 1) κ = 1`. Then `E_1 = γ E` satisfies `E_1^p = E_1`. -/
theorem smul_pow_eq_self {E : Derivation R A A} {γ κ : A}
    (hE : ∀ h, (E.toLinearMap ^ p) h = κ * E h) (hκ : E κ = 0) (h : γ ^ (p - 1) * κ = 1) :
    (γ • E).toLinearMap ^ p = (γ • E).toLinearMap := by
  have hγ := apply_eq_zero_of_pow_mul_eq_one h hκ
  have hp1 : γ ^ p * κ = γ := by
    rw [← Nat.sub_add_cancel hp.out.one_le, pow_succ, mul_right_comm, h, one_mul]
  refine LinearMap.ext fun g => ?_
  rw [smul_pow_apply hγ, hE, ← mul_assoc, hp1]
  rfl

/-- **The eigenvalue of a power.** If `E y = λ y`, then `E (y ^ n) = (n λ) y ^ n`. -/
theorem pow_mem_weightSpace {E : Derivation R A A} {i : ZMod p} {y : A}
    (hy : y ∈ weightSpace E i) (n : ℕ) : y ^ n ∈ weightSpace E ((n : ZMod p) * i) := by
  induction n with
  | zero => simpa using one_mem_weightSpace_zero E
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightSpace E ih hy

/-- **The monomial in the kernel.** Volume 9, Theorem 7.7.7, part 2 (Theorem 6.13.3, part 2), of the handbook, the identity `E_1(M) = 0`. Let `E y_1 = λ_1 y_1` and `E y_2 = λ_2 y_2` with `λ_1, λ_2 ∈ F_p`. Let `n_1 ≡ λ_2` and `n_2 ≡ -λ_1` modulo `p`. Then `E (y_1 ^ n_1 y_2 ^ n_2) = 0`. -/
theorem apply_pow_mul_pow_eq_zero {E : Derivation R A A} {λ₁ λ₂ : ZMod p} {y₁ y₂ : A}
    (h₁ : E y₁ = (ZMod.cast λ₁ : A) * y₁) (h₂ : E y₂ = (ZMod.cast λ₂ : A) * y₂) {n₁ n₂ : ℕ}
    (hn₁ : (n₁ : ZMod p) = λ₂) (hn₂ : (n₂ : ZMod p) = -λ₁) : E (y₁ ^ n₁ * y₂ ^ n₂) = 0 := by
  have hmem := mul_mem_weightSpace E (pow_mem_weightSpace (i := λ₁) h₁ n₁)
    (pow_mem_weightSpace (i := λ₂) h₂ n₂)
  rw [hn₁, hn₂, mem_weightSpace] at hmem
  rw [hmem, show λ₂ * λ₁ + -λ₁ * λ₂ = 0 by ring, ZMod.cast_zero, zero_mul]

/-- **The eigen-coordinate is close to the given element.** Volume 9, Theorem 7.7.7, part 2 (Theorem 6.13.3, part 2), of the handbook, the class of `y_r`. Let `E^p = E`, let `I` be an ideal with `E(I) ⊆ I`, and let `E f - λ f ∈ I`. Then the projection `y = π_λ f` satisfies `y - f ∈ I`. With `I = 𝔪²`, the classes of `y` and `f` in `𝔪/𝔪²` are equal. -/
theorem gradingProj_sub_mem (E : Derivation R A A) {I : Ideal A} (hI : ∀ a ∈ I, E a ∈ I)
    (i : ZMod p) {f : A} (hf : E f - (ZMod.cast i : A) * f ∈ I) :
    gradingProj E i f - f ∈ I := by
  have hstab : ∀ n : ℕ, ∀ a ∈ I,
      ((E.toLinearMap - ZMod.castHom (dvd_refl p) (Module.End R A) i) ^ n) a ∈ I := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih =>
      intro a ha
      rw [pow_succ', Module.End.mul_apply]
      have := ih a ha
      rw [LinearMap.sub_apply, castHom_moduleEnd_apply]
      exact I.sub_mem (hI _ this) (I.mul_mem_left _ this)
  have hp1 : p - 1 = (p - 1 - 1) + 1 := by have := hp.out.two_le; omega
  have hf' : (E.toLinearMap - ZMod.castHom (dvd_refl p) (Module.End R A) i) f ∈ I := by
    rw [LinearMap.sub_apply, castHom_moduleEnd_apply]
    exact hf
  have := hstab (p - 1 - 1) _ hf'
  rw [← Module.End.mul_apply, ← pow_succ, ← hp1] at this
  have heq : gradingProj E i f - f =
      -((E.toLinearMap - ZMod.castHom (dvd_refl p) (Module.End R A) i) ^ (p - 1)) f := by
    rw [gradingProj, LinearMap.sub_apply, Module.End.one_apply]
    ring
  rw [heq]
  exact I.neg_mem this

/-- **The normal form in case (R).** Volume 9, Theorem 7.7.7, part 1 (Theorem 6.13.3, part 1), of the handbook, the construction of `y`. Let `B` be a subalgebra that `E` maps into itself, with `x ∈ B`. Let `u E x = 1` with `u ∈ B` (so `E x` is a unit of `B`), and let `(u E)^p = 0`. Then for each `y_0 ∈ B` there are `y, z ∈ B` with `E y = 0` and `y_0 = y + x z`. -/
theorem exists_apply_eq_zero_of_isUnit (E : Derivation R A A) (B : Subalgebra R A)
    (hB : ∀ b ∈ B, E b ∈ B) {x u : A} (hx : x ∈ B) (hu : u ∈ B) (hux : u * E x = 1)
    (hnil : (u • E).toLinearMap ^ p = 0) {y₀ : A} (hy₀ : y₀ ∈ B) :
    ∃ y ∈ B, ∃ z ∈ B, E y = 0 ∧ y₀ = y + x * z := by
  have hB' : ∀ b ∈ B, (u • E) b ∈ B := fun b hb => by
    rw [Derivation.smul_apply, smul_eq_mul]
    exact B.mul_mem hu (hB b hb)
  have hux' : (u • E) x = 1 := by rw [Derivation.smul_apply, smul_eq_mul, hux]
  obtain ⟨b, hb, h⟩ := exists_taylor_of_mem (u • E) p hnil hux' B hB' hx hy₀
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
  refine ⟨b 0, (hb 0).1, ∑ i ∈ range (p - 1), x ^ i * b (i + 1), ?_, ?_, ?_⟩
  · exact B.sum_mem fun i _ => B.mul_mem (B.pow_mem hx i) (hb (i + 1)).1
  · have h0 := (hb 0).2
    rw [Derivation.smul_apply, smul_eq_mul] at h0
    have : E (b 0) = (u * E x) * E (b 0) := by rw [hux, one_mul]
    rw [this, mul_comm u, mul_assoc, h0, mul_zero]
  · rw [h]
    conv_lhs => rw [hp1, sum_range_succ']
    rw [pow_zero, one_mul, mul_sum, add_comm]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    ring

end Ring

section Field

variable {k F Γ₀ : Type*} [Field k] [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ₀]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] {v : Valuation F Γ₀} {R : Type*} [CommRing R]
  [Algebra R F]

/-- **The normalized derivation in case (R) is nilpotent.** Volume 9, Theorem 7.7.7, part 1 (Theorem 6.13.3, part 1), of the handbook, the identity `E'^p = 0`. Let `[F : F^p] = p ^ 2`, let `c` be an element that is not a `p`-th power, and let `E` be a derivation with `E c = 0` and `E x ≠ 0`. Then `E' = (E x)⁻¹ E` satisfies `E'^p = 0`. -/
theorem inv_smul_pow_eq_zero (hF : IsAnalyticRegime F p 1) {c : F} (hc : ∀ b : F, b ^ p ≠ c)
    {E : Derivation R F F} (hEc : E c = 0) {x : F} (hx : E x ≠ 0) :
    ((E x)⁻¹ • E).toLinearMap ^ p = 0 := by
  set E' : Derivation R F F := (E x)⁻¹ • E with hE'
  have hE'x : E' x = 1 := by rw [hE', Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx]
  have hE'0 : E' ≠ 0 := fun h => by
    rw [h, Derivation.zero_apply] at hE'x
    exact zero_ne_one hE'x
  have hE'c : E' c = 0 := by rw [hE', Derivation.smul_apply, hEc, smul_zero]
  obtain ⟨κ, hκ, -⟩ := exists_pow_eq_mul hF hc hE'0 hE'c
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have hκ0 : κ = 0 := by
    have := hκ x
    rw [hE'x, mul_one, hq, pow_succ, Module.End.mul_apply, Derivation.toLinearMap_eq_coe,
      Derivation.coeFn_coe, hE'x, pow_succ, Module.End.mul_apply, Derivation.coeFn_coe,
      Derivation.map_one_eq_zero, map_zero] at this
    exact this.symm
  refine LinearMap.ext fun h => ?_
  rw [hκ h, hκ0, zero_mul, LinearMap.zero_apply]

/-- **The normal form in case (R), over the field.** Volume 9, Theorem 7.7.7, part 1 (Theorem 6.13.3, part 1), of the handbook, the construction of `y` and the claim `y ∈ F^p(c)`. Let `[F : F^p] = p ^ 2`, let `c` be an element that is not a `p`-th power, and let `E` be a derivation with `E c = 0`. Let `B` be a subalgebra that `E` maps into itself, with `x ∈ B`, `E x ≠ 0` and `(E x)⁻¹ ∈ B`. Then for each `y_0 ∈ B` there are `y, z ∈ B` with `E y = 0`, `y_0 = y + x z` and `y ∈ F^p(c)`. -/
theorem exists_mem_pthPowerAdjoin_of_isUnit (hF : IsAnalyticRegime F p 1) {c : F}
    (hc : ∀ b : F, b ^ p ≠ c) {E : Derivation R F F} (hEc : E c = 0) (B : Subalgebra R F)
    (hB : ∀ b ∈ B, E b ∈ B) {x : F} (hxB : x ∈ B) (hx : E x ≠ 0) (hu : (E x)⁻¹ ∈ B) {y₀ : F}
    (hy₀ : y₀ ∈ B) :
    ∃ y ∈ B, ∃ z ∈ B, E y = 0 ∧ y₀ = y + x * z ∧ y ∈ pthPowerAdjoin p c := by
  obtain ⟨y, hy, z, hz, hEy, h⟩ := exists_apply_eq_zero_of_isUnit E B hB hxB hu
    (inv_mul_cancel₀ hx) (inv_smul_pow_eq_zero hF hc hEc hx) hy₀
  have hE0 : E ≠ 0 := fun h => hx (by rw [h, Derivation.zero_apply])
  exact ⟨y, hy, z, hz, hEy, h, (apply_eq_zero_iff_mem hF hc hE0 hEc y).mp hEy⟩

/-- **The monomial decides `c` in case (N).** Volume 9, Theorem 7.7.7, part 2 (Theorem 6.13.3, part 2), of the handbook, the claims `E_1(M) = 0` and `F^p(M) = F^p(c)`, over the field. Let `[F : F^p] = p ^ 2`, let `c` be an element that is not a `p`-th power, and let `E ≠ 0` be a derivation with `E c = 0`. Let `γ ≠ 0`, and let `y_1, y_2` be eigenvectors of `γ E` with eigenvalues `λ_1, λ_2 ∈ F_p`. Let `n_1 ≡ λ_2` and `n_2 ≡ -λ_1` modulo `p`, and let `M = y_1 ^ n_1 y_2 ^ n_2` be an element that is not a `p`-th power. Then `c` is good if and only if `M` is good. -/
theorem isGoodElement_iff_monomial (hF : IsAnalyticRegime F p 1) {m : ℕ} {c : F}
    (hc : ∀ b : F, b ^ p ≠ c) {E : Derivation R F F} (hE : E ≠ 0) (hEc : E c = 0) {γ : F}
    (hγ : γ ≠ 0) {λ₁ λ₂ : ZMod p} {y₁ y₂ : F} (h₁ : (γ • E) y₁ = (ZMod.cast λ₁ : F) * y₁)
    (h₂ : (γ • E) y₂ = (ZMod.cast λ₂ : F) * y₂) {n₁ n₂ : ℕ} (hn₁ : (n₁ : ZMod p) = λ₂)
    (hn₂ : (n₂ : ZMod p) = -λ₁) (hM : ∀ b : F, b ^ p ≠ y₁ ^ n₁ * y₂ ^ n₂) :
    IsGoodElement k v p m c ↔ IsGoodElement k v p m (y₁ ^ n₁ * y₂ ^ n₂) := by
  have hD : γ • E ≠ 0 := by
    intro h
    refine hE (Derivation.ext fun t => ?_)
    have := congrArg (fun D : Derivation R F F => D t) h
    simp only [Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply,
      mul_eq_zero, hγ, false_or] at this
    rw [this, Derivation.zero_apply]
  have hDc : (γ • E) c = 0 := by rw [Derivation.smul_apply, hEc, smul_zero]
  exact isGoodElement_iff_of_derivation hF hc hM hD hDc
    (apply_pow_mul_pow_eq_zero h₁ h₂ hn₁ hn₂)

end Field

end T3StepRankOne

end Singularity
