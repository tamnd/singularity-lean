/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Rulings.Rulings
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A generator with no ruling (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes the algebraic part of the subsection "A generator with no ruling" of Section 11.61 of Volume 9 of the handbook: the identity (11.61.1), Theorem 11.61.4, parts 1, 2, 3 and 6, as far as they are algebra, and Exercises 1, 2 and 3.

## Main results

* `identity_11_61_1`, `exercise1_W`, `exercise3_identity`: the identity (11.61.1) `X₁^p + X₁ = U^p (V^(p^2) - V)` for `X₁ = U V^p - W`, the identity of Exercise 1 for `W = θ x₂^p - x₃`, and the identity `Z^p + Z = U (v^(p^2) - v)` of Exercise 3.
* `fStar_not_pow`, `bStar_not_pow`, `pthPowerAdjoin_fStar` (Theorem 11.61.4, part 1): if `x₃` is a ruling of `E` over `K` and `x₂ ∈ K` has `x₂^(p^2) ≠ x₂`, then `f_* = (x₃^p + x₃)(x₂^(p^2) - x₂)^(p - 1)` and `b_* = (x₃^p + x₃)/(x₂^(p^2) - x₂)` are not `p`-th powers, and `E^p(f_*) = E^p(b_*)`.
* `derivation_pow_char`, `derivation_fStar` (Theorem 11.61.4, part 1): `D(a^p) = 0` and `D f_* = (x₂^(p^2) - x₂)^(p - 1) D x₃ + (x₃^p + x₃)(x₂^(p^2) - x₂)^(p - 2) D x₂` for each derivation `D`.
* `hermitianSwap`, `hermitianSwap_hermitianSwap`, `hermitianEquiv`, `hermitianSwap_relation`, `hermitianQuotientEquiv` (Theorem 11.61.4, part 2): the substitution `U ↦ T`, `V ↦ x₂`, `W ↦ T x₂^p - x₃` is an involution of the polynomial ring in three variables. It maps the Hermitian relation `W^p + W - U^p V - U V^p` to `T^p (x₂^(p^2) - x₂) - (x₃^p + x₃)`, so it gives an isomorphism of the two quotient rings.
* `hermitianForm`, `pderiv_hermitianForm`, `hermitianForm_euler`, `hermitianForm_isHomogeneous`, `hermitianForm_no_common_zero` (Theorem 11.61.4, part 3): the partial derivatives `W^p`, `X₀^p`, `-V^p`, `-U^p` of `G = X₀ W^p + X₀^p W - U^p V - U V^p`, the Euler relation `∑ Xᵢ ∂ᵢG = G`, the degree `p + 1`, and the absence of a common zero of the partial derivatives.
* `card_forms_eq_choose`, `one_le_choose_three`, `exercise2` (Theorem 11.61.4, part 3, and Exercise 2): there are `C(p, 3) ≥ 1` monomials of degree `p - 3` in `4` variables, and `C(3, 3) = 1`, `C(5, 3) = 10`, `C(7, 3) = 35`.
* `fStar_eq_mul_unit`, `valuation_epsilon`, `sub_pow_expand`, `fStar_expand`, `exponent_dvd_iff`, `exponent_mem_iff`, `nsmul_add_nsmul_lt`, `fStar_value_lt` (Theorem 11.61.4, part 6): `f_* = x₂^(p - 1) x₃ ε` with `ε = (1 + x₃^(p - 1))(1 - x₂^(p^2 - 1))^(p - 1)` of value `1`, the expansion of `f_*` with the exponents `((p^2 - 1) r + p - 1, j)` for `r ≤ p - 1` and `j ∈ {1, p}`, the fact that only `((p - 1) p^2, p)` lies in `p ℕ^2`, and the fact that `(p - 1, 1)` has the least value when `γ₂, γ₃ > 0`.

## What is not proved

The geometry of Theorem 11.61.4 is not in Lean, and the module does not use it as a hypothesis in a theorem. These are: the smoothness and the irreducibility of the Hermitian surface `S` (the module proves only that the partial derivatives have no common zero), the canonical sheaf `ω_S = O_S(p - 3)` and `dim H^0(S, ω_S) = C(p, 3)` as a dimension of a cohomology group (the module proves only the count of the monomials), part 4 (`E'(b_*^{1/p}) ≅ k(S × S)` and the forms on `S × S`), part 5 (no ruling carries a one-term element, which needs Lemma 11.61.3), and the step of part 6, which uses Theorem 11.53.5. The isomorphism of part 2 is proved for the affine coordinate rings, not for the function fields. Exercise 3 asks also for `F'_1(v) = k(v, Z)`, which is not in Lean: only the identity is.
-/

namespace Singularity

namespace T7Rulings

/-! ### The identities of the Hermitian relation -/

section Identities

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]

omit hp [CharP A p] in
/-- The identity `x^(p^2) = (x^p)^p`. -/
theorem pow_sq_eq_pow_pow (x : A) : x ^ (p ^ 2) = (x ^ p) ^ p := by
  rw [← pow_mul, sq]

/-- **Identity (11.61.1).** If `W^p + W = U^p V + U V^p`, then `X₁ = U V^p - W` satisfies `X₁^p + X₁ = U^p (V^(p^2) - V)`. This is also the first part of Exercise 1 of Section 11.61. -/
theorem identity_11_61_1 {U V W : A} (h : W ^ p + W = U ^ p * V + U * V ^ p) :
    (U * V ^ p - W) ^ p + (U * V ^ p - W) = U ^ p * (V ^ (p ^ 2) - V) := by
  rw [sub_pow_char, mul_pow, pow_sq_eq_pow_pow]
  linear_combination (-1 : A) * h

/-- **Exercise 1 of Section 11.61, second part.** If `θ^p (x₂^(p^2) - x₂) = x₃^p + x₃`, then `W = θ x₂^p - x₃` satisfies `W^p + W = θ^p x₂ + θ x₂^p`. -/
theorem exercise1_W {θ x₂ x₃ : A} (h : θ ^ p * (x₂ ^ (p ^ 2) - x₂) = x₃ ^ p + x₃) :
    (θ * x₂ ^ p - x₃) ^ p + (θ * x₂ ^ p - x₃) = θ ^ p * x₂ + θ * x₂ ^ p := by
  rw [pow_sq_eq_pow_pow] at h
  rw [sub_pow_char, mul_pow]
  linear_combination h

/-- **Exercise 3 of Section 11.61, the identity.** If `W^p + W = U^p v^p + U (v^p)^p`, that is the Hermitian relation with `V = v^p`, then `Z = W - U v` satisfies `Z^p + Z = U (v^(p^2) - v)`. -/
theorem exercise3_identity {U v W : A} (h : W ^ p + W = U ^ p * v ^ p + U * (v ^ p) ^ p) :
    (W - U * v) ^ p + (W - U * v) = U * (v ^ (p ^ 2) - v) := by
  rw [sub_pow_char, mul_pow, pow_sq_eq_pow_pow]
  linear_combination h

end Identities

/-! ### Theorem 11.61.4, part 1 -/

section Derivations

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ} [hp : Fact p.Prime]
  [CharP A p]

omit hp in
/-- **A derivation kills `p`-th powers.** In characteristic `p`, `D (a^p) = 0`. -/
theorem derivation_pow_char (D : Derivation R A A) (a : A) : D (a ^ p) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- **The form `d f_*` of Theorem 11.61.4, part 1.** For each derivation `D`, `D f_* = (x₂^(p^2) - x₂)^(p - 1) D x₃ + (x₃^p + x₃)(x₂^(p^2) - x₂)^(p - 2) D x₂`, where `f_* = (x₃^p + x₃)(x₂^(p^2) - x₂)^(p - 1)`. -/
theorem derivation_fStar (D : Derivation R A A) (x₂ x₃ : A) :
    D ((x₃ ^ p + x₃) * (x₂ ^ (p ^ 2) - x₂) ^ (p - 1)) =
      (x₂ ^ (p ^ 2) - x₂) ^ (p - 1) * D x₃ +
        (x₃ ^ p + x₃) * (x₂ ^ (p ^ 2) - x₂) ^ (p - 2) * D x₂ := by
  have h1 : ((p - 1 : ℕ) : A) = -1 := by
    rw [Nat.cast_sub hp.out.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  have h2 : p - 1 - 1 = p - 2 := by omega
  rw [D.leibniz, D.leibniz_pow, map_add, map_sub, pow_sq_eq_pow_pow, derivation_pow_char,
    derivation_pow_char, h2]
  simp only [nsmul_eq_mul, smul_eq_mul, h1]
  ring

end Derivations

section FStar

open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **Theorem 11.61.4, part 1, for `f_*`.** Let `x₃` be a ruling of `E` over `K`, as `E' = K(x₃)` with `K = F'_1(x₂)`, and let `x₂ ∈ K` with `x₂^(p^2) ≠ x₂`. Then `f_* = (x₃^p + x₃)(x₂^(p^2) - x₂)^(p - 1)` is not a `p`-th power in `E`. The proof uses the derivative in `x₃`, which is `(x₂^(p^2) - x₂)^(p - 1) ≠ 0`. -/
theorem fStar_not_pow {x₃ : E} (hx : IsRuling K x₃) {x₂ : K} (hd : x₂ ^ (p ^ 2) ≠ x₂) :
    ∀ c : E, c ^ p ≠ (x₃ ^ p + x₃) * algebraMap K E ((x₂ ^ (p ^ 2) - x₂) ^ (p - 1)) := by
  have : (x₃ ^ p + x₃) * algebraMap K E ((x₂ ^ (p ^ 2) - x₂) ^ (p - 1)) =
      aeval x₃ (C ((x₂ ^ (p ^ 2) - x₂) ^ (p - 1)) * (X ^ p + X)) := by
    simp only [map_mul, map_add, map_pow, aeval_C, aeval_X]
    ring
  rw [this]
  refine forall_pow_ne_aeval hx ?_
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, derivative_X_pow,
    derivative_X, CharP.cast_eq_zero, map_zero, zero_mul, zero_add, mul_one]
  exact C_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr hd))

omit hp [CharP K p] in
/-- If `x₂^(p^2) ≠ x₂` in `K`, then the image of `x₂^(p^2) - x₂` in `E` is not zero. -/
theorem algebraMap_sub_ne_zero {x₂ : K} (hd : x₂ ^ (p ^ 2) ≠ x₂) :
    algebraMap K E (x₂ ^ (p ^ 2) - x₂) ≠ 0 :=
  (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hd)

omit [CharP K p] in
/-- The identity `(x₃^p + x₃) / d * d^p = (x₃^p + x₃) d^(p-1)` for `d = x₂^(p^2) - x₂ ≠ 0`. -/
theorem bStar_mul_pow {x₃ : E} {x₂ : K} (hd : x₂ ^ (p ^ 2) ≠ x₂) :
    (x₃ ^ p + x₃) / algebraMap K E (x₂ ^ (p ^ 2) - x₂) * algebraMap K E (x₂ ^ (p ^ 2) - x₂) ^ p =
      (x₃ ^ p + x₃) * algebraMap K E ((x₂ ^ (p ^ 2) - x₂) ^ (p - 1)) := by
  set d := algebraMap K E (x₂ ^ (p ^ 2) - x₂)
  have hd' : d ≠ 0 := algebraMap_sub_ne_zero hd
  have : d ^ p = d ^ (p - 1) * d := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [map_pow, this, mul_comm (d ^ (p - 1)), ← mul_assoc, div_mul_cancel₀ _ hd']

/-- **Theorem 11.61.4, part 1, for `b_*`.** In the setting of `fStar_not_pow`, `b_* = (x₃^p + x₃)/(x₂^(p^2) - x₂)` is not a `p`-th power in `E`. -/
theorem bStar_not_pow {x₃ : E} (hx : IsRuling K x₃) {x₂ : K} (hd : x₂ ^ (p ^ 2) ≠ x₂) :
    ∀ c : E, c ^ p ≠ (x₃ ^ p + x₃) / algebraMap K E (x₂ ^ (p ^ 2) - x₂) := by
  intro c hc
  apply fStar_not_pow hx hd (c * algebraMap K E (x₂ ^ (p ^ 2) - x₂))
  rw [mul_pow, hc, bStar_mul_pow hd]

omit [CharP K p] in
/-- **Theorem 11.61.4, part 1, the fields.** `E^p(f_*) = E^p(b_*)`, because `f_* = (x₂^(p^2) - x₂)^p b_*`. -/
theorem pthPowerAdjoin_fStar {x₃ : E} {x₂ : K} (hd : x₂ ^ (p ^ 2) ≠ x₂) :
    pthPowerAdjoin p ((x₃ ^ p + x₃) * algebraMap K E ((x₂ ^ (p ^ 2) - x₂) ^ (p - 1))) =
      pthPowerAdjoin p ((x₃ ^ p + x₃) / algebraMap K E (x₂ ^ (p ^ 2) - x₂)) := by
  have := pthPowerAdjoin_pow_mul_add_pow p (algebraMap_sub_ne_zero (E := E) hd)
    ((x₃ ^ p + x₃) / algebraMap K E (x₂ ^ (p ^ 2) - x₂)) 0
  rwa [zero_pow hp.out.ne_zero, add_zero, mul_comm (algebraMap K E (x₂ ^ (p ^ 2) - x₂) ^ p),
    bStar_mul_pow hd] at this

end FStar

/-! ### Theorem 11.61.4, part 2 -/

section Swap

open MvPolynomial

variable (R : Type*) [CommRing R] (p : ℕ)

/-- **The substitution of Theorem 11.61.4, part 2.** On `R[X₀, X₁, X₂]` it maps `X₀ ↦ X₀`, `X₁ ↦ X₁` and `X₂ ↦ X₀ X₁^p - X₂`. Read `X₀, X₁, X₂` as `U, V, W` on one side and as `T, x₂, x₃` on the other side: then `U ↦ T`, `V ↦ x₂`, `W ↦ T x₂^p - x₃`, and the inverse maps `x₃ ↦ U V^p - W = X₁` of (11.61.1). -/
noncomputable def hermitianSwap : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  aeval ![X 0, X 1, X 0 * X 1 ^ p - X 2]

/-- **The substitution is an involution.** -/
theorem hermitianSwap_hermitianSwap (f : MvPolynomial (Fin 3) R) :
    hermitianSwap R p (hermitianSwap R p f) = f := by
  have : (hermitianSwap R p).comp (hermitianSwap R p) = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [hermitianSwap]
  exact AlgHom.congr_fun this f

/-- **The substitution as an algebra isomorphism.** -/
noncomputable def hermitianEquiv : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  AlgEquiv.ofAlgHom (hermitianSwap R p) (hermitianSwap R p)
    (AlgHom.ext (hermitianSwap_hermitianSwap R p))
    (AlgHom.ext (hermitianSwap_hermitianSwap R p))

/-- The affine **Hermitian relation** `W^p + W - U^p V - U V^p`, with `U, V, W = X₀, X₁, X₂`. Its zero set is the chart `X₀ ≠ 0` of the Hermitian surface `S`, and its function field is `F'_1`. -/
noncomputable def hermitianRelation : MvPolynomial (Fin 3) R :=
  X 2 ^ p + X 2 - X 0 ^ p * X 1 - X 0 * X 1 ^ p

/-- The relation `T^p (x₂^(p^2) - x₂) - (x₃^p + x₃)` of `θ = b_*^{1/p}` over `k[x₂, x₃]`, with `T, x₂, x₃ = X₀, X₁, X₂`. -/
noncomputable def bStarRelation : MvPolynomial (Fin 3) R :=
  X 0 ^ p * (X 1 ^ (p ^ 2) - X 1) - (X 2 ^ p + X 2)

/-- **Theorem 11.61.4, part 2, the relations.** The substitution maps the Hermitian relation to the relation of `θ = b_*^{1/p}`. -/
theorem hermitianSwap_relation [Fact p.Prime] [CharP R p] :
    hermitianSwap R p (hermitianRelation R p) = bStarRelation R p := by
  simp only [hermitianRelation, bStarRelation, hermitianSwap, map_sub, map_add, map_mul, map_pow,
    aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [sub_pow_char, mul_pow, pow_sq_eq_pow_pow]
  ring

/-- **Theorem 11.61.4, part 2, the isomorphism.** The coordinate ring `R[U, V, W]/(W^p + W - U^p V - U V^p)` of the affine Hermitian surface is isomorphic to `R[T, x₂, x₃]/(T^p (x₂^(p^2) - x₂) - (x₃^p + x₃))` by `U ↦ T`, `V ↦ x₂`, `W ↦ T x₂^p - x₃`. The function fields of these domains are `F'_1` and `M = k(x₂, x₃, θ)`. -/
noncomputable def hermitianQuotientEquiv [Fact p.Prime] [CharP R p] :
    (MvPolynomial (Fin 3) R ⧸ Ideal.span {hermitianRelation R p}) ≃ₐ[R]
      MvPolynomial (Fin 3) R ⧸ Ideal.span {bStarRelation R p} :=
  Ideal.quotientEquivAlg _ _ (hermitianEquiv R p) (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x => Ideal.span {x}) (hermitianSwap_relation R p).symm)

end Swap

/-! ### Theorem 11.61.4, part 3 -/

section Form

open MvPolynomial

variable (R : Type*) [CommRing R] (p : ℕ)

/-- The **Hermitian form** `G = X₀ W^p + X₀^p W - U^p V - U V^p` in the homogeneous coordinates `X₀, W, U, V = X 0, X 1, X 2, X 3` of `ℙ^3`. Its zero set is the Hermitian surface `S`. -/
noncomputable def hermitianForm : MvPolynomial (Fin 4) R :=
  X 0 * X 1 ^ p + X 0 ^ p * X 1 - X 2 ^ p * X 3 - X 2 * X 3 ^ p

variable [hp : Fact p.Prime] [CharP R p]

omit hp in
/-- **The partial derivatives of the Hermitian form.** They are `W^p`, `X₀^p`, `-V^p` and `-U^p`, because `p = 0` in `R`. -/
theorem pderiv_hermitianForm :
    pderiv 0 (hermitianForm R p) = X 1 ^ p ∧ pderiv 1 (hermitianForm R p) = X 0 ^ p ∧
      pderiv 2 (hermitianForm R p) = -X 3 ^ p ∧ pderiv 3 (hermitianForm R p) = -X 2 ^ p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hermitianForm, pderiv_X, CharP.cast_eq_zero]

omit hp in
/-- **The Euler relation of the Hermitian form.** `∑ Xᵢ ∂ᵢG = G`. This is the Euler relation `∑ Xᵢ ∂ᵢG = (p + 1) G` for the degree `p + 1`, since `p + 1 = 1` in `R`. -/
theorem hermitianForm_euler :
    ∑ i : Fin 4, X i * pderiv i (hermitianForm R p) = hermitianForm R p := by
  obtain ⟨h0, h1, h2, h3⟩ := pderiv_hermitianForm R p
  rw [Fin.sum_univ_four, h0, h1, h2, h3, hermitianForm]
  ring

omit hp [CharP R p] in
/-- **The Hermitian form has degree `p + 1`.** -/
theorem hermitianForm_isHomogeneous : (hermitianForm R p).IsHomogeneous (p + 1) := by
  have h1 : ∀ i j : Fin 4, (X i * X j ^ p : MvPolynomial (Fin 4) R).IsHomogeneous (p + 1) := by
    intro i j
    have := (isHomogeneous_X R i).mul ((isHomogeneous_X R j).pow p)
    rwa [one_mul, add_comm] at this
  have h2 : ∀ i j : Fin 4, (X i ^ p * X j : MvPolynomial (Fin 4) R).IsHomogeneous (p + 1) := by
    intro i j
    have := ((isHomogeneous_X R i).pow p).mul (isHomogeneous_X R j)
    rwa [one_mul] at this
  exact (((h1 0 1).add (h2 0 1)).sub (h2 2 3)).sub (h1 2 3)

/-- **The partial derivatives have no common zero.** Over a domain, a common zero of the four partial derivatives of the Hermitian form is `0`. So they have no common zero in `ℙ^3`, which is the hypothesis of the Jacobian criterion for the smoothness of `S`. -/
theorem hermitianForm_no_common_zero [IsDomain R] (x : Fin 4 → R)
    (h : ∀ i, eval x (pderiv i (hermitianForm R p)) = 0) : x = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := pderiv_hermitianForm R p
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  rw [h0, eval_pow, eval_X, pow_eq_zero_iff hp.out.ne_zero] at e0
  rw [h1, eval_pow, eval_X, pow_eq_zero_iff hp.out.ne_zero] at e1
  rw [h2, map_neg, eval_pow, eval_X, neg_eq_zero, pow_eq_zero_iff hp.out.ne_zero] at e2
  rw [h3, map_neg, eval_pow, eval_X, neg_eq_zero, pow_eq_zero_iff hp.out.ne_zero] at e3
  funext i
  fin_cases i
  exacts [e1, e0, e3, e2]

end Form

/-- **The number of the forms of degree `p - 3`.** The monomials of degree `p - 3` in `4` variables are the multisets of size `p - 3` in `Fin 4`. There are `C(p, 3)` of them. This is the dimension of `H^0(ℙ^3, O(p - 3))`, which is `dim H^0(S, ω_S)` by Theorem 11.61.4, part 3. -/
theorem card_forms_eq_choose {p : ℕ} (hp3 : 3 ≤ p) :
    Fintype.card (Sym (Fin 4) (p - 3)) = p.choose 3 := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show 4 + (p - 3) - 1 = p by omega,
    Nat.choose_symm hp3]

/-- **`C(p, 3) ≥ 1` for `p ≥ 3`.** -/
theorem one_le_choose_three {p : ℕ} (hp3 : 3 ≤ p) : 1 ≤ p.choose 3 :=
  Nat.choose_pos hp3

/-- **Exercise 2 of Section 11.61.** The dimensions `C(p, 3)` for `p = 3, 5, 7` are `1`, `10` and `35`. For `p = 3` the degree `p - 3` is `0`. -/
theorem exercise2 : Nat.choose 3 3 = 1 ∧ Nat.choose 5 3 = 10 ∧ Nat.choose 7 3 = 35 ∧ 3 - 3 = 0 := by
  decide

/-! ### Theorem 11.61.4, part 6 -/

section PartSix

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]

/-- **The unit `ε` of Theorem 11.61.4.** `f_* = x₂^(p - 1) x₃ ε` with `ε = (1 + x₃^(p - 1))(1 - x₂^(p^2 - 1))^(p - 1)`. -/
theorem fStar_eq_mul_unit (x₂ x₃ : A) :
    (x₃ ^ p + x₃) * (x₂ ^ (p ^ 2) - x₂) ^ (p - 1) =
      x₂ ^ (p - 1) * x₃ * ((1 + x₃ ^ (p - 1)) * (1 - x₂ ^ (p ^ 2 - 1)) ^ (p - 1)) := by
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have hneg : (-1 : A) ^ (p - 1) = 1 := by
    have h := neg_one_pow_char A p
    rw [← Nat.sub_add_cancel hp1, pow_succ] at h
    linear_combination (-1 : A) * h
  have e1 : x₃ ^ p + x₃ = x₃ * (1 + x₃ ^ (p - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1]
    ring
  have e2 : x₂ ^ (p ^ 2) - x₂ = -1 * (x₂ * (1 - x₂ ^ (p ^ 2 - 1))) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp2]
    ring
  rw [e1, e2, mul_pow, mul_pow, hneg]
  ring

omit hp [CharP A p] in
/-- **The unit `ε` has the value `1`.** If `ν(x₂), ν(x₃) > 0`, that is `v x₂ < 1` and `v x₃ < 1`, and `m, n ≠ 0`, then `v ((1 + x₃^m)(1 - x₂^n)^k) = 1`. With `m = p - 1`, `n = p^2 - 1` and `k = p - 1` this is the unit `ε` of `fStar_eq_mul_unit`. -/
theorem valuation_epsilon {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀)
    {x₂ x₃ : A} (h₂ : v x₂ < 1) (h₃ : v x₃ < 1) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℕ) :
    v ((1 + x₃ ^ m) * (1 - x₂ ^ n) ^ k) = 1 := by
  have a : v (x₃ ^ m) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le h₃ hm
  have b : v (x₂ ^ n) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le h₂ hn
  rw [map_mul, map_pow, Valuation.map_one_add_of_lt v a, Valuation.map_one_sub_of_lt v b, one_pow,
    one_mul]

omit hp [CharP A p] in
/-- **The expansion of `(x^(m + 1) - x)^n`.** It is `∑_{r ≤ n} (-1)^(n - r) C(n, r) x^(m r + n)`. -/
theorem sub_pow_expand (x : A) (m n : ℕ) :
    (x ^ (m + 1) - x) ^ n =
      ∑ r ∈ Finset.range (n + 1), (-1) ^ (n - r) * (n.choose r : A) * x ^ (m * r + n) := by
  rw [sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [neg_pow, ← pow_mul, show m * r + n = (m + 1) * r + (n - r) by zify [hrn]; ring, pow_add]
  ring

omit [CharP A p] in
/-- **The support of `f_*`.** `f_* = ∑_{r ≤ p - 1} (-1)^(p - 1 - r) C(p - 1, r) (x₂^((p^2 - 1) r + p - 1) x₃^p + x₂^((p^2 - 1) r + p - 1) x₃)`. So each exponent of `f_*` in `(x₂, x₃)` has the form `((p^2 - 1) r + p - 1, j)` with `r ≤ p - 1` and `j ∈ {1, p}`. -/
theorem fStar_expand (x₂ x₃ : A) :
    (x₃ ^ p + x₃) * (x₂ ^ (p ^ 2) - x₂) ^ (p - 1) =
      ∑ r ∈ Finset.range (p - 1 + 1), (-1) ^ (p - 1 - r) * ((p - 1).choose r : A) *
        (x₂ ^ ((p ^ 2 - 1) * r + (p - 1)) * x₃ ^ p + x₂ ^ ((p ^ 2 - 1) * r + (p - 1)) * x₃) := by
  have hp2 : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)
  have e := sub_pow_expand x₂ (p ^ 2 - 1) (p - 1)
  rw [hp2] at e
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **The exponents of `f_*` in `p ℕ`.** For `r ≤ p - 1`, `p ∣ (p^2 - 1) r + (p - 1)` holds if and only if `r = p - 1`. The reason is `(p^2 - 1) r + (p - 1) + (r + 1) = p (p r + 1)`. -/
theorem exponent_dvd_iff {p r : ℕ} (hp : p.Prime) (hr : r ≤ p - 1) :
    p ∣ (p ^ 2 - 1) * r + (p - 1) ↔ r = p - 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hsum : (p ^ 2 - 1) * r + (p - 1) + (r + 1) = p * (p * r + 1) := by
    zify [hp1, hp2]
    ring
  constructor
  · intro h
    have h' : p ∣ r + 1 := (Nat.dvd_add_right h).mp (by rw [hsum]; exact dvd_mul_right p _)
    have := Nat.le_of_dvd (Nat.succ_pos r) h'
    omega
  · rintro rfl
    have h' : p ∣ (p ^ 2 - 1) * (p - 1) + (p - 1) + p := by
      rw [Nat.sub_add_cancel hp1] at hsum
      rw [hsum]
      exact dvd_mul_right p _
    exact (Nat.dvd_add_left (dvd_refl p)).mp h'

/-- **Only one exponent of `f_*` lies in `p ℕ^2`.** For `r ≤ p - 1` and `j ∈ {1, p}`, the exponent `((p^2 - 1) r + p - 1, j)` lies in `p ℕ^2` if and only if `r = p - 1` and `j = p`. This is the exponent `((p - 1) p^2, p)`. So the exponent `(p - 1, 1)` is not in `p ℕ^2`. -/
theorem exponent_mem_iff {p r j : ℕ} (hp : p.Prime) (hr : r ≤ p - 1) (hj : j = 1 ∨ j = p) :
    (p ∣ (p ^ 2 - 1) * r + (p - 1) ∧ p ∣ j) ↔ (r = p - 1 ∧ j = p) := by
  rw [exponent_dvd_iff hp hr]
  rcases hj with rfl | rfl
  · rw [Nat.dvd_one, eq_comm (a := 1)]
  · simp

/-- **The exponent `((p - 1) p^2, p)`.** `(p^2 - 1)(p - 1) + (p - 1) = (p - 1) p^2`. -/
theorem exponent_top {p : ℕ} (hp : 1 ≤ p) : (p ^ 2 - 1) * (p - 1) + (p - 1) = (p - 1) * p ^ 2 := by
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
  zify [hp, hp2]
  ring

/-- **Larger exponents have larger values.** If `γ₂, γ₃ > 0`, `a ≤ e₁`, `b ≤ e₂` and `(a, b) ≠ (e₁, e₂)`, then `a γ₂ + b γ₃ < e₁ γ₂ + e₂ γ₃`. -/
theorem nsmul_add_nsmul_lt {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {γ₂ γ₃ : Γ} (h₂ : 0 < γ₂) (h₃ : 0 < γ₃) {a b e₁ e₂ : ℕ} (ha : a ≤ e₁) (hb : b ≤ e₂)
    (hne : a < e₁ ∨ b < e₂) : a • γ₂ + b • γ₃ < e₁ • γ₂ + e₂ • γ₃ := by
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hpos : 0 < d₁ • γ₂ + d₂ • γ₃ := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (nsmul_pos h₂ (by omega)) (nsmul_nonneg h₃.le _)
    · exact add_pos_of_nonneg_of_pos (nsmul_nonneg h₂.le _) (nsmul_pos h₃ (by omega))
  calc a • γ₂ + b • γ₃ < a • γ₂ + b • γ₃ + (d₁ • γ₂ + d₂ • γ₃) := lt_add_of_pos_right _ hpos
    _ = (a + d₁) • γ₂ + (b + d₂) • γ₃ := by rw [add_nsmul, add_nsmul]; abel

/-- **Theorem 11.61.4, part 6, the least term.** Let `γ₂, γ₃ > 0`. Each exponent `((p^2 - 1) r + p - 1, j)` of `f_*` with `r ≤ p - 1`, `j ∈ {1, p}` and `(r, j) ≠ (0, 1)` has a larger value than `(p - 1, 1)`. So the term `x₂^(p - 1) x₃` is the only term of least value, and its exponent is not in `p ℕ^2` (`exponent_mem_iff`). -/
theorem fStar_value_lt {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {γ₂ γ₃ : Γ} (h₂ : 0 < γ₂) (h₃ : 0 < γ₃) {p r j : ℕ} (hp : p.Prime) (hj : j = 1 ∨ j = p)
    (hrj : r ≠ 0 ∨ j ≠ 1) :
    (p - 1) • γ₂ + 1 • γ₃ < ((p ^ 2 - 1) * r + (p - 1)) • γ₂ + j • γ₃ := by
  have hp2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
  refine nsmul_add_nsmul_lt h₂ h₃ (Nat.le_add_left _ _) (by rcases hj with rfl | rfl <;>
    [rfl; exact hp.one_le]) ?_
  rcases hrj with h | h
  · left
    have : 0 < (p ^ 2 - 1) * r := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero h)
    omega
  · right
    rcases hj with rfl | rfl
    · exact absurd rfl h
    · exact hp.one_lt

end PartSix

end T7Rulings

end Singularity
