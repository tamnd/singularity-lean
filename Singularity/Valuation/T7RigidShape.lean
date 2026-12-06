/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7BoundedArcs
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.Pi.Interval

/-!
# Frobenius twists and rigid processes of height two (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic and combinatorial core of Section 11.47 of Volume 9 of the handbook, "Frobenius twists and rigid processes of height two". It uses the arcs, the Taylor polynomials and the weights of `Singularity.Valuation.T7BoundedArcs`, and the leading lines of `Singularity.Valuation.T7NewtonHeight`.

## The model

A class `ρ ∈ C_p = {0, …, p - 1} ^ m` is a map `κ → Fin p`, and `cls ρ` is its vector in `ℤ ^ m`. For `p = 2` the sum modulo `2` is `classXor` and the operation `σ \ ρ` is `classDiff`. An element of `k[x ^ {±1}, t]` is an element of `k[(κ → ℤ) × ℕ]`, and the ring `k[x ^ {±1}, u]` with the variables `u_σ` is `URing`. The Laurent monomial `x ^ A` is `xN`, and in a commutative ring `S` the monomials are given by a monoid map `X`, with `xc X ρ = X(ρ)`. The value `F(x, φ)` is `evalHom X (powersHom H φ) F`, and `tEval` is the substitution `t ↦ ∑_σ x ^ σ u_σ ^ p` (`tSum`). The sums `∑_ρ x ^ ρ r_ρ ^ p` form the subsemiring `frobSum`.

The Hahn field `𝓗` is not in Lean. So the direct sum `𝓗 = ⊕_ρ x ^ ρ 𝓗_p`, the projections `e_ρ` and the components `φ_σ` of a Hahn series are not in Lean. The results below are the identities in a polynomial ring or in any commutative ring of characteristic `p`, and the uniqueness in `k[x ^ {±1}][N]`.

## Main results

* `cls_add_cls_classXor` and `two_smul_cls_classDiff` (Exercise 1): `σ + (σ ⊕ ρ) = ρ + 2 (σ \ ρ)` and `2 (σ \ ρ) + ρ - (σ ⊕ ρ) = σ`. `exercise1_check` is the check of Lemma 11.47.1, part 2, for `F = x ^ 3 t ^ 3`.
* `isFrobSum_eval`, `existsUnique_components` and `eval_eq_sum_components` (Lemma 11.47.1, part 1): unique `𝓡_ρ ∈ k[x ^ {±1}, u]` with `F(x, ∑_σ x ^ σ u_σ ^ p) = ∑_ρ x ^ ρ 𝓡_ρ ^ p`, and `F(x, ∑_σ x ^ σ φ_σ ^ p) = ∑_ρ x ^ ρ 𝓡_ρ(x, (φ_σ)) ^ p` in each commutative `k`-algebra. The uniqueness is `eq_zero_of_sum_xc_pow`.
* `sum_sq_add_mul_sum_sq` and `components_eq_of_char_two` (Lemma 11.47.1, part 2): for `p = 2` and `F = P + t Q`, `𝓡_ρ = P_ρ(x, t) + ∑_σ x ^ (σ \ ρ) u_σ Q_(σ ⊕ ρ)(x, t)`.
* `existsUnique_frob_of_dvd` and `eval_eq_sum_frob` (Lemma 11.47.1, part 3): if each exponent of `t` in `F` is a multiple of `p`, then `F = ∑_ρ x ^ ρ R_ρ ^ p` with unique `R_ρ ∈ k[x ^ {±1}, t]`, and `F(x, φ) = ∑_ρ x ^ ρ R_ρ(x, φ) ^ p`.
* `exercise2_derivative`, `exercise2_odd` and `exercise2_even` (Exercise 2): for `F = P + t Q` with `P, Q ∈ k[t ^ 2]` in characteristic `2`, `∂F/∂t = Q`, `F ^ [2 l + 1] = Q ^ [2 l]` and `F ^ [2 l] = P ^ [2 l] + t Q ^ [2 l]`.
* `le_of_mem_leadingLine_rowZero`, `mem_leadingLine_filter` and `lt_of_eq_add` (Lemma 11.47.2, part 1): a point `(E, 0)` of the leading line is the initial exponent of the row `0`, and `g_{j+1} = g_j + h w(n_{j+1})` increases strictly.
* `exists_eq_add_smul` and `exists_class_rowZero` (Lemma 11.47.2, part 2): if `p ∣ h`, then the class `ρ*` of `E_j` does not depend on `j ≥ J`, and `ρ* ≠ 0`.
* `substT_twist_single` and `taylorPoly_twist` (the literal Frobenius twist after Theorem 11.47.4): for `F₀ = G(x, t ^ p)`, `Ψ_j(T) = Ψ^G_j(T ^ p)` along the arc `ψ^(p)`.
* `mul_sum_sq` (the identity of Theorem 11.47.6, part 2): `(∑_σ x ^ σ e_σ ^ 2) (∑_ρ x ^ ρ b_ρ ^ 2) = ∑_ρ x ^ ρ (∑_σ x ^ (σ \ ρ) e_σ b_(σ ⊕ ρ)) ^ 2`.
* `coeff_one_X_add_C_sq`, `exponent_rowTwo`, `eq_mul_sq_of_add_eq_zero`, `add_le_of_forall_lt`, `taylor_degree_two`, `cancel_char_two`, `degree_two_sum_sq`, `step_five_bound` and `step_six` (Steps 1 to 6 of the proof of Theorem 11.47.8): the characteristic `2` identities and the inequalities of the proof.
* `finite_of_contraction` and `not_injective_of_contraction` (Steps 6 and 7 of the proof of Theorem 11.47.8): the contraction of supports. A set of exponents with values in `[γ₀, Λ)` that is closed under the step `A = L + (A' - σ) / 2` of Step 6 is finite, so the exponents of an arc cannot have this closure.
* `example_exponents`, `example_values`, `exercise3_F₁` and `exercise3_F₂` (Example 11.47.10 and Exercise 3): the exponents `D + 2 M_{i+1}`, the values `g_0 < g_1 < g_2` and `w(π(f̂)) > Λ`, and the polynomials `F_1` and `F_2`.
* `pellM_mod_two_periodic`, `pellM_class_frequently` and `hasSum_two_pellVec` (Exercise 6): the classes of the `M_i` of the Pell arc have the period `4` and each of the four classes occurs infinitely often, and the doubled arc has the bound `√2`.

## What is not proved

* The Hahn field is not in Lean. So the projections `e_ρ`, the components `φ_σ` of a Hahn series and the direct sum `𝓗 = ⊕_ρ x ^ ρ 𝓗_p` are not in Lean. Lemma 11.47.1 is in Lean for a value `∑_σ x ^ σ φ_σ ^ p` in any commutative `k`-algebra, not for `e_ρ(F(x, φ))`.
* Lemma 11.47.2 is in Lean at the level of the exponents and the values. The relation `E_{j+1} = E_j + h n_{j+1}` of Lemma 11.45.3, part 2, and the relation `g_{j+1} = g_j + h w(n_{j+1})` are hypotheses of `exists_class_rowZero` and `lt_of_eq_add`, and the docstrings say so. The equality `w(e_ρ*(F₀(x, ψ_{<j}))) = g_j` needs `e_ρ*` and is not in Lean.
* Lemma 11.47.3, Theorems 11.47.4 and 11.47.5, and Corollaries 11.47.7 and 11.47.9 use the claim of Lemma 11.42.11, and are not in Lean.
* Theorem 11.47.6, parts 1, 3 and 4, uses the Hahn field and Lemma 6.10.1, and is not in Lean. Only the identity of part 2 is.
* Theorem 11.47.8 is in Lean at the level of its steps. The facts of Steps 5 and 6 about the arc `ψ` (that `Ls` is finite and that each exponent of `ψ` outside `α` has the form of Step 6) are hypotheses of `finite_of_contraction`, and its docstring says so.
* In Exercise 3, the claims that the pairs `0` and `1` do not stop and that the pair `2` stops are not in Lean. Only `F_1`, `F_2`, the exponents and the values are. In Exercise 6, the conclusions from Theorem 11.47.5 are not in Lean.
* Exercises 4 and 5 and Problem 11.47.11 are not in Lean. The problem is open.

## References

* The handbook, Volume 9, Section 11.47 (Lemmas 11.47.1 and 11.47.2, Theorems 11.47.6 and 11.47.8, Example 11.47.10, Exercises 1, 2, 3 and 6), and Sections 11.42, 11.44 and 11.45.
-/

open Finset AddMonoidAlgebra

namespace Singularity

namespace T7RigidShape

open T7BoundedArcs T7NewtonHeight

/-! ### Classes modulo `p` -/

section Classes

variable {κ : Type*}

/-- The vector of `ℤ ^ m` of a class `ρ ∈ C_p = {0, …, p - 1} ^ m`. -/
def cls {p : ℕ} (ρ : κ → Fin p) : κ → ℤ :=
  fun i => ((ρ i : ℕ) : ℤ)

@[simp]
theorem cls_apply {p : ℕ} (ρ : κ → Fin p) (i : κ) : cls ρ i = ((ρ i : ℕ) : ℤ) :=
  rfl

theorem cls_zero {p : ℕ} [NeZero p] : cls (0 : κ → Fin p) = 0 := by
  funext i
  simp

/-- **Classes** (Volume 9, Section 11.47, the setting, of the handbook). Each `A ∈ ℤ ^ m` is
`ρ + p B` for a class `ρ ∈ C_p`. -/
theorem exists_cls (p : ℕ) [NeZero p] (A : κ → ℤ) :
    ∃ ρ : κ → Fin p, ∃ B : κ → ℤ, A = cls ρ + (p : ℤ) • B := by
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  refine ⟨fun i => ⟨(A i % p).toNat, ?_⟩, fun i => A i / p, ?_⟩
  · have h1 := Int.emod_nonneg (A i) hp.ne'
    have h2 := Int.emod_lt_of_pos (A i) hp
    generalize A i % p = r at h1 h2
    omega
  · funext i
    simp only [cls_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (A i) hp.ne')]
    exact (Int.emod_add_mul_ediv (A i) p).symm

/-- **Classes** (Volume 9, Section 11.47, the setting, of the handbook). The class `ρ` and the
vector `B` of `A = ρ + p B` are unique. -/
theorem cls_inj {p : ℕ} [NeZero p] {ρ ρ' : κ → Fin p} {B B' : κ → ℤ}
    (h : cls ρ + (p : ℤ) • B = cls ρ' + (p : ℤ) • B') : ρ = ρ' ∧ B = B' := by
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have key : ∀ i, (ρ i : ℕ) = ρ' i ∧ B i = B' i := by
    intro i
    have hi := congrFun h i
    simp only [cls_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h1 : ((ρ i : ℕ) : ℤ) % p = (ρ i : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (ρ i).isLt)
    have h2 : ((ρ' i : ℕ) : ℤ) % p = (ρ' i : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (ρ' i).isLt)
    have h3 : ((ρ i : ℕ) : ℤ) = (ρ' i : ℕ) := by
      rw [← h1, ← h2, ← Int.add_mul_emod_self_left _ (p : ℤ) (B i), hi,
        Int.add_mul_emod_self_left]
    refine ⟨by exact_mod_cast h3, ?_⟩
    rw [h3] at hi
    exact mul_left_cancel₀ hp.ne' (add_left_cancel hi)
  exact ⟨funext fun i => Fin.ext (key i).1, funext fun i => (key i).2⟩

/-- The class `0` is the class of the vectors of `p ℤ ^ m`. -/
theorem cls_eq_zero_iff {p : ℕ} [NeZero p] {ρ : κ → Fin p} {B : κ → ℤ} :
    ρ = 0 ↔ ∀ i, (p : ℤ) ∣ (cls ρ + (p : ℤ) • B) i := by
  constructor
  · rintro rfl i
    simp [cls_zero]
  · intro h
    have h' : ∀ i, ∃ C : ℤ, (cls ρ + (p : ℤ) • B) i = p * C := h
    choose C hC using h'
    have e : cls ρ + (p : ℤ) • B = cls (0 : κ → Fin p) + (p : ℤ) • C := by
      funext i
      rw [hC i, cls_zero]
      simp
    exact (cls_inj e).1

/-- `σ ⊕ ρ`: the sum of two classes of `C_2` modulo `2`. -/
def classXor (σ ρ : κ → Fin 2) : κ → Fin 2 :=
  σ + ρ

/-- `σ \ ρ`: the entry is `1` exactly where `σ` has the entry `1` and `ρ` has the entry `0`. -/
def classDiff (σ ρ : κ → Fin 2) : κ → Fin 2 :=
  fun i => if σ i = 1 ∧ ρ i = 0 then 1 else 0

/-- **Exercise 1, the first identity** (Volume 9, Section 11.47, of the handbook).
`σ + (σ ⊕ ρ) = ρ + 2 (σ \ ρ)`. -/
theorem cls_add_cls_classXor (σ ρ : κ → Fin 2) :
    cls σ + cls (classXor σ ρ) = cls ρ + 2 • cls (classDiff σ ρ) := by
  funext i
  simp only [cls_apply, classXor, classDiff, Pi.add_apply, Pi.smul_apply]
  generalize σ i = a
  generalize ρ i = b
  fin_cases a <;> fin_cases b <;> rfl

/-- **Exercise 1, the second identity** (Volume 9, Section 11.47, of the handbook).
`2 (σ \ ρ) + ρ - (σ ⊕ ρ) = σ`. -/
theorem two_smul_cls_classDiff (σ ρ : κ → Fin 2) :
    2 • cls (classDiff σ ρ) + cls ρ - cls (classXor σ ρ) = cls σ := by
  rw [add_comm, ← cls_add_cls_classXor]
  abel

theorem classXor_classXor (σ ρ : κ → Fin 2) : classXor σ (classXor σ ρ) = ρ := by
  funext i
  simp only [classXor, Pi.add_apply]
  generalize σ i = a
  generalize ρ i = b
  fin_cases a <;> fin_cases b <;> rfl

end Classes

/-! ### The identity of characteristic `2` -/

section CharTwo

variable {κ : Type*} {S : Type*} [CommRing S]

/-- The Laurent monomial `x ^ ρ` of a class. -/
abbrev xc (X : Multiplicative (κ → ℤ) →* S) {p : ℕ} (ρ : κ → Fin p) : S :=
  X (Multiplicative.ofAdd (cls ρ))

theorem xc_mul_xc_classDiff_sq (X : Multiplicative (κ → ℤ) →* S) (σ ρ : κ → Fin 2) :
    xc X ρ * xc X (classDiff σ ρ) ^ 2 = xc X σ * xc X (classXor σ ρ) := by
  simp only [xc, ← map_pow, ← map_mul, ← ofAdd_nsmul, ← ofAdd_add]
  rw [cls_add_cls_classXor]

/-- **The identity of Lemma 11.47.1, part 2** (Volume 9 of the handbook). In a commutative ring
of characteristic `2`, let `s = ∑_σ x ^ σ u_σ ^ 2`. Then
`∑_ρ x ^ ρ a_ρ ^ 2 + s ∑_ρ x ^ ρ b_ρ ^ 2 = ∑_ρ x ^ ρ (a_ρ + ∑_σ x ^ (σ \ ρ) u_σ b_(σ ⊕ ρ)) ^ 2`.
With `a_ρ = P_ρ(x, t)` and `b_ρ = Q_ρ(x, t)` this is the formula for `𝓡_ρ`. -/
theorem sum_sq_add_mul_sum_sq [Fintype κ] [DecidableEq κ] [CharP S 2] (X : Multiplicative (κ → ℤ) →* S) (u a b : (κ → Fin 2) → S) :
    (∑ ρ, xc X ρ * a ρ ^ 2) + (∑ σ, xc X σ * u σ ^ 2) * ∑ ρ, xc X ρ * b ρ ^ 2 =
      ∑ ρ, xc X ρ * (a ρ + ∑ σ, xc X (classDiff σ ρ) * u σ * b (classXor σ ρ)) ^ 2 := by
  have hsq : ∀ ρ, (a ρ + ∑ σ, xc X (classDiff σ ρ) * u σ * b (classXor σ ρ)) ^ 2 =
      a ρ ^ 2 + ∑ σ, xc X (classDiff σ ρ) ^ 2 * u σ ^ 2 * b (classXor σ ρ) ^ 2 := by
    intro ρ
    rw [add_pow_char, sum_pow_char]
    simp only [mul_pow]
  rw [Finset.sum_mul]
  simp only [hsq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft σ)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h := xc_mul_xc_classDiff_sq X σ ρ
  have hx : classXor σ ρ = σ + ρ := rfl
  rw [hx] at h ⊢
  simp only [Equiv.coe_addLeft]
  linear_combination (u σ ^ 2 * b (σ + ρ) ^ 2) * h.symm

/-- **Exercise 1, the check of Lemma 11.47.1, part 2, for `m = 1` and `F = x ^ 3 t ^ 3`**
(Volume 9, Section 11.47, of the handbook). Here `P = 0`, `Q_1 = x t` and `Q_0 = 0`, so
`𝓡_0 = x ^ 2 u_1 t` and `𝓡_1 = x u_0 t`, with `t = u_0 ^ 2 + x u_1 ^ 2`. -/
theorem exercise1_check {R : Type*} [CommRing R] (x u₀ u₁ : R) :
    x ^ 3 * (u₀ ^ 2 + x * u₁ ^ 2) ^ 3 =
      (x ^ 2 * u₁ * (u₀ ^ 2 + x * u₁ ^ 2)) ^ 2 + x * (x * u₀ * (u₀ ^ 2 + x * u₁ ^ 2)) ^ 2 := by
  ring

/-- **The identity of the proof of Theorem 11.47.6, part 2** (Volume 9 of the handbook). The
case `a = 0` of `sum_sq_add_mul_sum_sq`: `(∑_σ x ^ σ e_σ ^ 2) (∑_ρ x ^ ρ b_ρ ^ 2) =
∑_ρ x ^ ρ (∑_σ x ^ (σ \ ρ) e_σ b_(σ ⊕ ρ)) ^ 2`. With `e_σ = (ψ - ψ_{<j})_σ` and `b = Q` this is
`x ^ ρ* Δ ^ 2 = e_ρ*((ψ - ψ_{<j}) Q(x, y))`. -/
theorem mul_sum_sq [Fintype κ] [DecidableEq κ] [CharP S 2] (X : Multiplicative (κ → ℤ) →* S)
    (e b : (κ → Fin 2) → S) :
    (∑ σ, xc X σ * e σ ^ 2) * ∑ ρ, xc X ρ * b ρ ^ 2 =
      ∑ ρ, xc X ρ * (∑ σ, xc X (classDiff σ ρ) * e σ * b (classXor σ ρ)) ^ 2 := by
  have h := sum_sq_add_mul_sum_sq X e (fun _ => 0) b
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero] at h
  exact h

/-- **Step 4 of the proof of Theorem 11.47.8** (Volume 9 of the handbook). Let
`a_l = ∑_ρ x ^ ρ a_(l, ρ) ^ 2` for `l = 0, 1, 2` and `t = ∑_σ x ^ σ u_σ ^ 2`. In characteristic
`2`, `a_0 + a_1 t + a_2 t ^ 2 = ∑_ρ x ^ ρ R_ρ ^ 2` with
`R_ρ = a_(0, ρ) + a_(2, ρ) t + ∑_σ x ^ (σ \ ρ) a_(1, σ ⊕ ρ) u_σ`. -/
theorem degree_two_sum_sq [Fintype κ] [DecidableEq κ] [CharP S 2]
    (X : Multiplicative (κ → ℤ) →* S) (u a₀ a₁ a₂ : (κ → Fin 2) → S) :
    (∑ ρ, xc X ρ * a₀ ρ ^ 2) + (∑ ρ, xc X ρ * a₁ ρ ^ 2) * (∑ σ, xc X σ * u σ ^ 2) +
        (∑ ρ, xc X ρ * a₂ ρ ^ 2) * (∑ σ, xc X σ * u σ ^ 2) ^ 2 =
      ∑ ρ, xc X ρ * (a₀ ρ + a₂ ρ * (∑ σ, xc X σ * u σ ^ 2) +
        ∑ σ, xc X (classDiff σ ρ) * u σ * a₁ (classXor σ ρ)) ^ 2 := by
  set t := ∑ σ, xc X σ * u σ ^ 2
  have h := sum_sq_add_mul_sum_sq X u (fun ρ => a₀ ρ + a₂ ρ * t) a₁
  rw [← h]
  have e : ∀ ρ, xc X ρ * (a₀ ρ + a₂ ρ * t) ^ 2 = xc X ρ * a₀ ρ ^ 2 + xc X ρ * a₂ ρ ^ 2 * t ^ 2 := by
    intro ρ
    rw [add_pow_char, mul_pow]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

end CharTwo

/-! ### Sums of `p`-th powers over the classes -/

section FrobSum

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
  {H : Type*} [CommRing H] [CharP H p]

/-- `y = ∑_ρ x ^ ρ r_ρ ^ p` for some family `r`. -/
def IsFrobSum (X : Multiplicative (κ → ℤ) →* H) (y : H) : Prop :=
  ∃ r : (κ → Fin p) → H, y = ∑ ρ, xc X ρ * r ρ ^ p

omit [CharP H p] in
theorem isFrobSum_zero (X : Multiplicative (κ → ℤ) →* H) : IsFrobSum (p := p) X 0 :=
  ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

theorem IsFrobSum.add {X : Multiplicative (κ → ℤ) →* H} {y z : H} (hy : IsFrobSum (p := p) X y)
    (hz : IsFrobSum (p := p) X z) : IsFrobSum (p := p) X (y + z) := by
  obtain ⟨r, rfl⟩ := hy
  obtain ⟨s, rfl⟩ := hz
  refine ⟨r + s, ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

omit [CharP H p] in
theorem isFrobSum_xc_mul (X : Multiplicative (κ → ℤ) →* H) (ρ : κ → Fin p) (r : H) :
    IsFrobSum (p := p) X (xc X ρ * r ^ p) := by
  refine ⟨fun ρ' => if ρ' = ρ then r else 0, ?_⟩
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro b _ hb
    simp [hb, zero_pow hp.out.ne_zero]
  · intro h
    exact absurd (Finset.mem_univ ρ) h

omit [CharP H p] in
/-- **Lemma 11.47.1, part 1, one monomial** (Volume 9 of the handbook). `x ^ A r ^ p` with
`A = ρ + p B` is `x ^ ρ (x ^ B r) ^ p`. -/
theorem isFrobSum_monomial (X : Multiplicative (κ → ℤ) →* H) (A : κ → ℤ) (r : H) :
    IsFrobSum (p := p) X (X (Multiplicative.ofAdd A) * r ^ p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ρ, B, rfl⟩ := exists_cls p A
  have e : X (Multiplicative.ofAdd (cls ρ + (p : ℤ) • B)) * r ^ p =
      xc X ρ * (X (Multiplicative.ofAdd B) * r) ^ p := by
    rw [natCast_zsmul, ofAdd_add, ofAdd_nsmul, map_mul, map_pow, mul_pow, xc]
    ring
  rw [e]
  exact isFrobSum_xc_mul X ρ _

/-- The sums `∑_ρ x ^ ρ r_ρ ^ p` form a subsemiring. -/
def frobSum (X : Multiplicative (κ → ℤ) →* H) : Subsemiring H where
  carrier := {y | IsFrobSum (p := p) X y}
  zero_mem' := isFrobSum_zero X
  add_mem' := IsFrobSum.add
  one_mem' := by
    have h := isFrobSum_monomial (p := p) X 0 1
    simpa using h
  mul_mem' := by
    rintro y z ⟨r, rfl⟩ ⟨s, rfl⟩
    let T : AddSubmonoid H :=
      { carrier := {y | IsFrobSum (p := p) X y}
        zero_mem' := isFrobSum_zero X
        add_mem' := IsFrobSum.add }
    change _ ∈ T
    rw [Finset.sum_mul]
    refine T.sum_mem fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine T.sum_mem fun ρ' _ => ?_
    have e : xc X ρ * r ρ ^ p * (xc X ρ' * s ρ' ^ p) =
        X (Multiplicative.ofAdd (cls ρ + cls ρ')) * (r ρ * s ρ') ^ p := by
      rw [ofAdd_add, map_mul, mul_pow]
      ring
    rw [e]
    exact isFrobSum_monomial X _ _

theorem mem_frobSum {X : Multiplicative (κ → ℤ) →* H} {y : H} :
    y ∈ frobSum (p := p) X ↔ IsFrobSum (p := p) X y :=
  Iff.rfl

end FrobSum

/-! ### Evaluation of Laurent polynomials -/

section Eval

variable {κ : Type*} {k : Type*} [Field k] {N : Type*} [AddCommMonoid N]
  {H : Type*} [CommRing H] [Algebra k H]

/-- The monomial map `x ^ A t ^ β ↦ X(A) Φ(β)`. -/
noncomputable def evalMon (X : Multiplicative (κ → ℤ) →* H) (Φ : Multiplicative N →* H) :
    Multiplicative ((κ → ℤ) × N) →* H where
  toFun a := X (Multiplicative.ofAdd (Multiplicative.toAdd a).1) *
    Φ (Multiplicative.ofAdd (Multiplicative.toAdd a).2)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
    ring

/-- The evaluation `k[x ^ {±1}, t] → H` with `x ↦ X` and `t ^ β ↦ Φ(β)`. For `N = ℕ` and
`Φ = powersHom H φ` this is `F ↦ F(x, φ)`. -/
noncomputable def evalHom (X : Multiplicative (κ → ℤ) →* H) (Φ : Multiplicative N →* H) :
    k[(κ → ℤ) × N] →ₐ[k] H :=
  AddMonoidAlgebra.lift k H ((κ → ℤ) × N) (evalMon X Φ)

theorem evalHom_single (X : Multiplicative (κ → ℤ) →* H) (Φ : Multiplicative N →* H)
    (a : (κ → ℤ) × N) (r : k) :
    evalHom X Φ (single a r) =
      algebraMap k H r * (X (Multiplicative.ofAdd a.1) * Φ (Multiplicative.ofAdd a.2)) := by
  rw [evalHom, lift_single, Algebra.smul_def]
  rfl

/-- The Laurent monomials `x ^ A` of `k[(κ → ℤ) × N]`. -/
noncomputable def xN : Multiplicative (κ → ℤ) →* k[(κ → ℤ) × N] where
  toFun A := single (Multiplicative.toAdd A, 0) 1
  map_one' := by
    rw [toAdd_one, one_def]
    rfl
  map_mul' A B := by
    rw [single_mul_single, mul_one, toAdd_mul, Prod.mk_add_mk, add_zero]

theorem xN_apply (A : κ → ℤ) :
    (xN : Multiplicative (κ → ℤ) →* k[(κ → ℤ) × N]) (Multiplicative.ofAdd A) = single (A, 0) 1 :=
  rfl

theorem evalHom_xN (X : Multiplicative (κ → ℤ) →* H) (Φ : Multiplicative N →* H) (A : κ → ℤ) :
    evalHom X Φ ((xN : Multiplicative (κ → ℤ) →* k[(κ → ℤ) × N]) (Multiplicative.ofAdd A)) =
      X (Multiplicative.ofAdd A) := by
  rw [xN_apply, evalHom_single]
  simp

/-- The evaluation commutes with an algebra map `f`: `f(F(x, Φ)) = F(f(x), f ∘ Φ)`. -/
theorem map_evalHom {H' : Type*} [CommRing H'] [Algebra k H'] (f : H →ₐ[k] H')
    (X : Multiplicative (κ → ℤ) →* H) (Φ : Multiplicative N →* H) (F : k[(κ → ℤ) × N]) :
    f (evalHom X Φ F) = evalHom ((f : H →* H').comp X) ((f : H →* H').comp Φ) F := by
  conv_lhs => rw [eq_sum_single F]
  conv_rhs => rw [eq_sum_single F]
  simp only [map_sum, evalHom_single, map_mul, AlgHom.commutes]
  rfl

end Eval

/-! ### Lemma 11.47.1 -/

section Components

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p]

/-- The value `t = ∑_σ x ^ σ u_σ ^ p`. -/
noncomputable def tSum {H : Type*} [CommRing H] (X : Multiplicative (κ → ℤ) →* H)
    (u : (κ → Fin p) → H) : H :=
  ∑ σ, xc X σ * u σ ^ p

/-- **Lemma 11.47.1, part 1, the existence** (Volume 9 of the handbook). Let `k` be perfect of
characteristic `p`, let `H` be a commutative `k`-algebra of characteristic `p`, let `X` give the
Laurent monomials `x ^ A` in `H`, and let `u_σ ∈ H`. For each `F ∈ k[x ^ {±1}, t]` the value
`F(x, ∑_σ x ^ σ u_σ ^ p)` is `∑_ρ x ^ ρ r_ρ ^ p` for some `r_ρ ∈ H`. -/
theorem isFrobSum_eval [PerfectRing k p] {H : Type*} [CommRing H] [Algebra k H] [CharP H p]
    (X : Multiplicative (κ → ℤ) →* H) (u : (κ → Fin p) → H) (F : k[(κ → ℤ) × ℕ]) :
    IsFrobSum (p := p) X (evalHom X (powersHom H (tSum X u)) F) := by
  rw [← mem_frobSum]
  conv => arg 2; rw [eq_sum_single F]
  rw [map_sum]
  refine Subsemiring.sum_mem _ fun a _ => ?_
  rw [evalHom_single, powersHom_apply, toAdd_ofAdd]
  refine Subsemiring.mul_mem _ ?_ (Subsemiring.mul_mem _ ?_ (Subsemiring.pow_mem _ ?_ _))
  · have h := isFrobSum_monomial (p := p) X 0 (algebraMap k H ((frobeniusEquiv k p).symm (F.coeff a)))
    rw [← map_pow, frobeniusEquiv_symm_pow_p] at h
    exact mem_frobSum.2 (by simpa using h)
  · have h := isFrobSum_monomial (p := p) X a.1 1
    exact mem_frobSum.2 (by simpa using h)
  · exact Subsemiring.sum_mem _ fun σ _ => isFrobSum_xc_mul X σ (u σ)

/-- The ring `k[x ^ {±1}, u]` of Lemma 11.47.1, with the variables `u_σ`, `σ ∈ C_p`. -/
abbrev URing (κ : Type*) (k : Type*) [Field k] (p : ℕ) : Type _ :=
  k[(κ → ℤ) × ((κ → Fin p) → ℕ)]

/-- The variable `u_σ` of `URing`. -/
noncomputable def uVar (σ : κ → Fin p) : URing κ k p :=
  single (0, Pi.single σ 1) 1

omit [Fintype κ] [DecidableEq κ] hp in
/-- `k[x ^ {±1}][N]` has the characteristic `p` of `k`. -/
instance charP_laurent {N : Type*} [AddCommMonoid N] : CharP k[(κ → ℤ) × N] p :=
  charP_of_injective_algebraMap (algebraMap k _).injective p

/-- The substitution `t ↦ ∑_σ x ^ σ u_σ ^ p` from `k[x ^ {±1}, t]` to `URing`. -/
noncomputable def tEval : k[(κ → ℤ) × ℕ] →ₐ[k] URing κ k p :=
  evalHom xN (powersHom _ (tSum xN uVar))

omit hp [CharP k p] in
theorem tEval_xN (A : κ → ℤ) :
    tEval (p := p) ((xN : Multiplicative (κ → ℤ) →* k[(κ → ℤ) × ℕ]) (Multiplicative.ofAdd A)) =
      (xN : Multiplicative (κ → ℤ) →* URing κ k p) (Multiplicative.ofAdd A) :=
  evalHom_xN _ _ A

omit hp [CharP k p] in
theorem tEval_t :
    tEval (p := p) (single ((0 : κ → ℤ), 1) (1 : k)) = tSum xN (uVar (k := k)) := by
  rw [tEval, evalHom_single, map_one, one_mul, ofAdd_zero, map_one, one_mul, powersHom_apply,
    toAdd_ofAdd, pow_one]

/-- The `p`-th power of an element of `k[M]` in characteristic `p`. -/
theorem pow_char_eq_sum {M : Type*} [AddCommMonoid M] (D : k[M]) :
    D ^ p = ∑ a ∈ D.coeff.support, single (p • a) (D.coeff a ^ p) := by
  have : CharP k[M] p := charP_of_injective_algebraMap (algebraMap k _).injective p
  conv_lhs => rw [eq_sum_single D]
  rw [sum_pow_char]
  simp only [single_pow]

/-- **Lemma 11.47.1, the uniqueness** (Volume 9 of the handbook). Let `N` be a commutative monoid
on which `b ↦ p b` is injective. If `∑_ρ x ^ ρ D_ρ ^ p = 0` in `k[x ^ {±1}][N]`, then each
`D_ρ = 0`. The `x`-exponents of `x ^ ρ D_ρ ^ p` lie in the class of `ρ`, and the Frobenius map is
injective. -/
theorem eq_zero_of_sum_xc_pow {N : Type*} [AddCommMonoid N]
    (hN : Function.Injective fun b : N => p • b) (D : (κ → Fin p) → k[(κ → ℤ) × N])
    (h : ∑ ρ, xc xN ρ * D ρ ^ p = 0) (ρ₀ : κ → Fin p) : D ρ₀ = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have key : ∀ (ρ : κ → Fin p) (a : (κ → ℤ) × N) (A : κ → ℤ) (β : N),
      ((cls ρ, (0 : N)) + p • a = (cls ρ₀ + (p : ℤ) • A, p • β) ↔ ρ = ρ₀ ∧ a = (A, β)) := by
    intro ρ a A β
    constructor
    · intro e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, zero_add] at e1 e2
      rw [← natCast_zsmul] at e1
      obtain ⟨h1, h2⟩ := cls_inj e1
      exact ⟨h1, Prod.ext h2 (hN e2)⟩
    · rintro ⟨rfl, rfl⟩
      ext
      · simp
      · simp
  classical
  refine AddMonoidAlgebra.coeff_inj.1 (Finsupp.ext fun m => ?_)
  obtain ⟨A, β⟩ := m
  have hc := congrArg (fun P => P.coeff (cls ρ₀ + (p : ℤ) • A, p • β)) h
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hc
  have hterm : ∀ ρ, (xc xN ρ * D ρ ^ p).coeff (cls ρ₀ + (p : ℤ) • A, p • β) =
      if ρ = ρ₀ then (D ρ).coeff (A, β) ^ p else 0 := by
    intro ρ
    rw [xc, xN_apply, pow_char_eq_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [single_mul_single, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      key]
    by_cases hρ : ρ = ρ₀
    · simp only [hρ, true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [Finsupp.notMem_support_iff.1 hm, zero_pow hp.out.ne_zero]
    · simp [hρ]
  have h0 : (D ρ₀).coeff (A, β) ^ p = 0 := by
    rw [Finset.sum_congr rfl fun ρ _ => hterm ρ, Finset.sum_ite_eq'] at hc
    simpa using hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (pow_eq_zero_iff hp.out.ne_zero).1 h0

/-- **Lemma 11.47.1, part 1** (Volume 9 of the handbook). Let `k` be perfect of characteristic
`p`, and let `F ∈ k[x ^ {±1}, t]`. There are unique `𝓡_ρ ∈ k[x ^ {±1}, u]`, `ρ ∈ C_p`, with
`F(x, ∑_σ x ^ σ u_σ ^ p) = ∑_ρ x ^ ρ 𝓡_ρ ^ p`. -/
theorem existsUnique_components [PerfectRing k p] (F : k[(κ → ℤ) × ℕ]) :
    ∃! R : (κ → Fin p) → URing κ k p,
      tEval F = ∑ ρ, xc xN ρ * R ρ ^ p := by
  obtain ⟨R, hR⟩ := isFrobSum_eval (p := p) (H := URing κ k p) xN uVar F
  refine ⟨R, hR.symm ▸ rfl, fun R' hR' => ?_⟩
  have hN : Function.Injective fun b : (κ → Fin p) → ℕ => p • b := by
    intro b b' e
    funext σ
    have := congrFun e σ
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  funext ρ
  have h : ∑ ρ, xc xN ρ * (R' ρ - R ρ) ^ p = 0 := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hR', ← hR]
    exact sub_self _
  exact sub_eq_zero.1 (eq_zero_of_sum_xc_pow hN _ h ρ)

/-- The evaluation `u_σ ↦ φ_σ` of the variables of `URing`. -/
noncomputable def uEval {H : Type*} [CommRing H] (φ : (κ → Fin p) → H) :
    Multiplicative ((κ → Fin p) → ℕ) →* H where
  toFun β := ∏ σ, φ σ ^ (Multiplicative.toAdd β σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

omit hp [CharP k p] in
theorem uEval_uVar {H : Type*} [CommRing H] [Algebra k H] (X : Multiplicative (κ → ℤ) →* H)
    (φ : (κ → Fin p) → H) (σ : κ → Fin p) :
    evalHom X (uEval φ) (uVar (k := k) σ) = φ σ := by
  rw [uVar, evalHom_single]
  simp only [map_one, one_mul]
  change X 1 * ∏ σ', φ σ' ^ (Pi.single σ 1 : (κ → Fin p) → ℕ) σ' = φ σ
  rw [map_one, one_mul, Finset.prod_eq_single σ]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ σ) h

omit hp [CharP k p] in
/-- **Lemma 11.47.1, part 1, the value at `φ`** (Volume 9 of the handbook). Let `𝓡_ρ` be the
elements of `existsUnique_components`, let `H` be a commutative `k`-algebra, and let `φ_σ ∈ H`.
Then `F(x, ∑_σ x ^ σ φ_σ ^ p) = ∑_ρ x ^ ρ 𝓡_ρ(x, (φ_σ)) ^ p`. In the Hahn field `𝓗` the element
`φ` is `∑_σ x ^ σ φ_σ ^ p` for its components `φ_σ`, so this is the decomposition of `F(x, φ)` over
the classes. -/
theorem eval_eq_sum_components {H : Type*} [CommRing H] [Algebra k H]
    (X : Multiplicative (κ → ℤ) →* H) (φ : (κ → Fin p) → H) (F : k[(κ → ℤ) × ℕ])
    (R : (κ → Fin p) → URing κ k p)
    (hR : tEval F = ∑ ρ, xc xN ρ * R ρ ^ p) :
    evalHom X (powersHom H (tSum X φ)) F = ∑ ρ, xc X ρ * (evalHom X (uEval φ) (R ρ)) ^ p := by
  have hX : ((evalHom (k := k) X (uEval φ) : URing κ k p →ₐ[k] H) : URing κ k p →* H).comp xN =
      X :=
    MonoidHom.ext fun A => evalHom_xN X (uEval φ) (Multiplicative.toAdd A)
  have hT : ((evalHom (k := k) X (uEval φ) : URing κ k p →ₐ[k] H) : URing κ k p →* H).comp
      (powersHom _ (tSum xN uVar)) = powersHom H (tSum X φ) := by
    refine MonoidHom.ext fun n => ?_
    simp only [MonoidHom.coe_comp, MonoidHom.coe_ofClass, Function.comp_apply, powersHom_apply,
      map_pow, tSum, map_sum, map_mul, xc, evalHom_xN, uEval_uVar]
  have h := congrArg (evalHom (k := k) X (uEval φ)) hR
  rw [tEval, map_evalHom, hX, hT] at h
  rw [h]
  simp only [map_sum, map_mul, map_pow, xc, evalHom_xN]

end Components

section PartsTwoThree

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : Type*} [Field k]

/-- **Lemma 11.47.1, part 2** (Volume 9 of the handbook). Let `p = 2`, and let
`F = ∑_ρ x ^ ρ P_ρ ^ 2 + t ∑_ρ x ^ ρ Q_ρ ^ 2` with `P_ρ, Q_ρ ∈ k[x ^ {±1}, t]`. Then the elements
`𝓡_ρ` of part 1 are `𝓡_ρ = P_ρ(x, t) + ∑_σ x ^ (σ \ ρ) u_σ Q_(σ ⊕ ρ)(x, t)` with
`t = ∑_σ x ^ σ u_σ ^ 2`. -/
theorem components_eq_of_char_two [CharP k 2] [PerfectRing k 2] (F : k[(κ → ℤ) × ℕ])
    (P Q : (κ → Fin 2) → k[(κ → ℤ) × ℕ])
    (hF : F = ∑ ρ, xc xN ρ * P ρ ^ 2 + single (0, 1) 1 * ∑ ρ, xc xN ρ * Q ρ ^ 2)
    (R : (κ → Fin 2) → URing κ k 2) (hR : tEval F = ∑ ρ, xc xN ρ * R ρ ^ 2) (ρ : κ → Fin 2) :
    R ρ = tEval (P ρ) + ∑ σ, xc (xN : Multiplicative (κ → ℤ) →* URing κ k 2) (classDiff σ ρ) *
      uVar σ * tEval (Q (classXor σ ρ)) := by
  have he : tEval (p := 2) F = ∑ ρ, xc xN ρ * (tEval (P ρ)) ^ 2 +
      (∑ σ, xc xN σ * uVar σ ^ 2) * ∑ ρ, xc xN ρ * (tEval (Q ρ)) ^ 2 := by
    rw [hF]
    simp only [map_add, map_sum, map_mul, map_pow, xc, tEval_xN, tEval_t]
    rfl
  rw [sum_sq_add_mul_sum_sq] at he
  have hu := (existsUnique_components (p := 2) F).unique hR he
  exact congrFun hu ρ

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- **Lemma 11.47.1, part 3** (Volume 9 of the handbook). Let `k` be perfect of characteristic
`p`. If `∂F/∂t = 0`, that is each exponent of `t` in `F` is a multiple of `p`, then
`F = ∑_ρ x ^ ρ R_ρ ^ p` with unique `R_ρ ∈ k[x ^ {±1}, t]`. -/
theorem existsUnique_frob_of_dvd [PerfectRing k p] (F : k[(κ → ℤ) × ℕ])
    (hF : SuppIn (fun a => p ∣ a.2) F) :
    ∃! R : (κ → Fin p) → k[(κ → ℤ) × ℕ], F = ∑ ρ, xc xN ρ * R ρ ^ p := by
  have hmem : F ∈ frobSum (p := p) (xN : Multiplicative (κ → ℤ) →* k[(κ → ℤ) × ℕ]) := by
    rw [eq_sum_single F]
    refine Subsemiring.sum_mem _ fun a ha => ?_
    obtain ⟨b, hb⟩ := hF a ha
    have e : single a (F.coeff a) = (xN : Multiplicative (κ → ℤ) →* k[(κ → ℤ) × ℕ])
        (Multiplicative.ofAdd a.1) * single (0, b) ((frobeniusEquiv k p).symm (F.coeff a)) ^ p := by
      rw [single_pow, frobeniusEquiv_symm_pow_p, xN_apply, single_mul_single, one_mul]
      congr 1
      ext
      · simp
      · simp [hb]
    rw [e]
    exact isFrobSum_monomial _ _ _
  obtain ⟨R, hR⟩ := hmem
  refine ⟨R, hR, fun R' hR' => ?_⟩
  have hN : Function.Injective fun b : ℕ => p • b := by
    intro b b' e
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos e
  funext ρ
  have h : ∑ ρ, xc xN ρ * (R' ρ - R ρ) ^ p = 0 := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hR', ← hR, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_sum_xc_pow hN _ h ρ)

omit hp [CharP k p] in
/-- **Lemma 11.47.1, part 3, the value at `φ`** (Volume 9 of the handbook). If
`F = ∑_ρ x ^ ρ R_ρ ^ p`, then `F(x, φ) = ∑_ρ x ^ ρ R_ρ(x, φ) ^ p` for each `φ` in a commutative
`k`-algebra. -/
theorem eval_eq_sum_frob {H : Type*} [CommRing H] [Algebra k H] (X : Multiplicative (κ → ℤ) →* H)
    (φ : H) {F : k[(κ → ℤ) × ℕ]} {R : (κ → Fin p) → k[(κ → ℤ) × ℕ]}
    (hR : F = ∑ ρ, xc xN ρ * R ρ ^ p) :
    evalHom X (powersHom H φ) F = ∑ ρ, xc X ρ * (evalHom X (powersHom H φ) (R ρ)) ^ p := by
  rw [hR]
  simp only [map_sum, map_mul, map_pow, xc, evalHom_xN]

end PartsTwoThree

/-! ### Exercise 2: the Hasse derivatives in characteristic `2` -/

section Hasse

open Polynomial

variable {R : Type*} [CommRing R]

/-- `(X G) ^ [l + 1] = X G ^ [l + 1] + G ^ [l]` for the Hasse derivatives. -/
theorem hasseDeriv_succ_X_mul (l : ℕ) (G : R[X]) :
    hasseDeriv (l + 1) (X * G) = X * hasseDeriv (l + 1) G + hasseDeriv l G := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [Polynomial.coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff,
      show n + 1 + (l + 1) = n + l + 1 + 1 by ring, coeff_X_mul,
      show n + (l + 1) = n + l + 1 by ring, show n + 1 + l = n + l + 1 by ring,
      Nat.choose_succ_succ]
    push_cast
    ring

variable [CharP R 2]

theorem derivative_expand_two (P : R[X]) : derivative (expand R 2 P) = 0 := by
  rw [derivative_expand, show ((2 : ℕ) : R[X]) = C ((2 : ℕ) : R) from (map_natCast C 2).symm,
    CharP.cast_eq_zero, C_0, zero_mul, mul_zero]

theorem hasseDeriv_odd_expand_two (P : R[X]) (l : ℕ) :
    hasseDeriv (2 * l + 1) (expand R 2 P) = 0 :=
  hasseDeriv_eq_zero_of_derivative_eq_zero (p := 2) (derivative_expand_two P) (by omega)

/-- **Exercise 2, the first claim** (Volume 9, Section 11.47, of the handbook). Let `p = 2` and
`F = P + t Q` with `P, Q ∈ k[x ^ {±1}, t ^ 2]`. Then `∂F/∂t = Q`. -/
theorem exercise2_derivative (P Q : R[X]) :
    derivative (expand R 2 P + X * expand R 2 Q) = expand R 2 Q := by
  simp [derivative_expand_two]

/-- **Exercise 2, the second claim** (Volume 9, Section 11.47, of the handbook).
`F ^ [2 l + 1] = Q ^ [2 l]`. -/
theorem exercise2_odd (P Q : R[X]) (l : ℕ) :
    hasseDeriv (2 * l + 1) (expand R 2 P + X * expand R 2 Q) = hasseDeriv (2 * l) (expand R 2 Q) := by
  rw [map_add, hasseDeriv_odd_expand_two, zero_add, hasseDeriv_succ_X_mul,
    hasseDeriv_odd_expand_two, mul_zero, zero_add]

/-- **Exercise 2, the third claim** (Volume 9, Section 11.47, of the handbook).
`F ^ [2 l] = P ^ [2 l] + t Q ^ [2 l]`. -/
theorem exercise2_even (P Q : R[X]) (l : ℕ) :
    hasseDeriv (2 * l) (expand R 2 P + X * expand R 2 Q) =
      hasseDeriv (2 * l) (expand R 2 P) + X * hasseDeriv (2 * l) (expand R 2 Q) := by
  rcases l with _ | l
  · simp
  · rw [map_add, show 2 * (l + 1) = 2 * l + 1 + 1 by ring, hasseDeriv_succ_X_mul,
      hasseDeriv_odd_expand_two, add_zero]

end Hasse

/-! ### Lemma 11.47.2: row zero rises -/

section RowZero

/-- A point of the leading line that satisfies `q` is a point of the leading line of the part
`q`. -/
theorem mem_leadingLine_filter {A Γ : Type*} [LinearOrder Γ] {w : A → Γ} {F : Finset A}
    {q : A → Prop} [DecidablePred q] {a : A} (ha : a ∈ leadingLine w F) (hq : q a) :
    a ∈ leadingLine w (F.filter q) := by
  rw [mem_leadingLine] at ha ⊢
  exact ⟨Finset.mem_filter.2 ⟨ha.1, hq⟩, fun b hb => ha.2 b (Finset.mem_filter.1 hb).1⟩

variable {κ : Type*}

/-- **Lemma 11.47.2, part 1, the row `0`** (Volume 9 of the handbook). If `(E, 0)` is a point
of the leading line of `P` for `w_{1,j}`, then no point `(A, 0)` of the row `0` has a smaller
value: `w(E) ≤ w(A)`. So `E` is the initial exponent of the row `0`. -/
theorem le_of_mem_leadingLine_rowZero {k Γ : Type*} [Field k] [AddCommGroup Γ] [LinearOrder Γ]
    (w : (κ → ℤ) →+ Γ) (τ : Γ) {P : k[(κ → ℤ) × ℕ]} {E : κ → ℤ}
    (hE : (E, 0) ∈ leadingLine (rowWeight w τ) P.coeff.support) {A : κ → ℤ}
    (hA : (A, 0) ∈ P.coeff.support) : w E ≤ w A := by
  have h := (mem_leadingLine.1 hE).2 _ hA
  simpa [rowWeight_apply] using h

/-- **Lemma 11.47.2, part 1, the growth** (Volume 9 of the handbook). If
`g_{j+1} = g_j + h w(n_{j+1})` for `j ≥ J` with `h ≥ 1` and `w(n_i) > 0`, then `g_j` increases
strictly for `j ≥ J`. The relation is Lemma 11.45.3 of the handbook. -/
theorem lt_of_eq_add {g τ : ℕ → ℝ} {h J : ℕ} (hh : 0 < h) (hτ : ∀ j, 0 < τ j)
    (hg : ∀ j, J ≤ j → g (j + 1) = g j + h * τ (j + 1)) {j j' : ℕ} (hj : J ≤ j) (hjj' : j < j') :
    g j < g j' := by
  induction j' with
  | zero => omega
  | succ j' ih =>
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have step : g j' < g (j' + 1) := by
      rw [hg j' (by omega)]
      have := mul_pos hh' (hτ (j' + 1))
      linarith
    rcases (Nat.lt_succ_iff.1 hjj').lt_or_eq with h | h
    · exact (ih h).trans step
    · subst h
      exact step

/-- If `E_{j+1} = E_j + h n_{j+1}` for `j ≥ J` and `p ∣ h`, then `E_j - E_J ∈ p ℤ ^ m`. -/
theorem exists_eq_add_smul {E n : ℕ → κ → ℤ} {h p J : ℕ} (hdvd : p ∣ h)
    (hE : ∀ j, J ≤ j → E (j + 1) = E j + h • n (j + 1)) :
    ∀ j, J ≤ j → ∃ B : κ → ℤ, E j = E J + (p : ℤ) • B := by
  obtain ⟨q, rfl⟩ := hdvd
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ j hj ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + q • n (j + 1), ?_⟩
    rw [hE j hj, hB, smul_add, natCast_zsmul, natCast_zsmul, mul_smul, add_assoc]

/-- **Lemma 11.47.2, part 2** (Volume 9 of the handbook). Let `E_{j+1} = E_j + h n_{j+1}` for
`j ≥ J` (Lemma 11.45.3, part 2, of the handbook), let `p ∣ h`, and let `E_J ∉ p ℤ ^ m` (the line
`J` is of the first kind). Then the class `ρ*` of `E_j` modulo `p` does not depend on `j ≥ J`,
and `ρ* ≠ 0`. -/
theorem exists_class_rowZero {E n : ℕ → κ → ℤ} {h p J : ℕ} [NeZero p] (hdvd : p ∣ h)
    (hE : ∀ j, J ≤ j → E (j + 1) = E j + h • n (j + 1)) (hJ : ¬ ∀ i, (p : ℤ) ∣ E J i) :
    ∃ ρ : κ → Fin p, ρ ≠ 0 ∧ ∀ j, J ≤ j → ∃ B : κ → ℤ, E j = cls ρ + (p : ℤ) • B := by
  obtain ⟨ρ, B₀, hB₀⟩ := exists_cls p (E J)
  refine ⟨ρ, fun hρ => hJ ?_, fun j hj => ?_⟩
  · rw [hB₀]
    exact cls_eq_zero_iff.1 hρ
  · obtain ⟨B, hB⟩ := exists_eq_add_smul hdvd hE j hj
    exact ⟨B₀ + B, by rw [hB, hB₀, smul_add, add_assoc]⟩

end RowZero

/-! ### The Frobenius twist -/

section Twist

variable {κ : Type*} {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] [CharP k p] in
/-- The twist `t ↦ t ^ p` on a monomial. -/
theorem substT_twist_single (a : (κ → ℤ) × ℕ) (r : k) :
    substT (single (0, p) 1) (single a r) = single (a.1, p * a.2) r := by
  rw [substT_single, single_pow, one_pow, single_mul_single, mul_one]
  congr 1
  ext
  · simp
  · simp [mul_comm]

/-- **The literal Frobenius twist** (Volume 9, the remark after Theorem 11.47.4, of the handbook).
For `F₀ = G(x, t ^ p)` the Taylor polynomial is `Ψ_j(T) = Ψ^G_j(T ^ p)`, where `Ψ^G_j` is the
Taylor polynomial of `G` along the arc `ψ^(p) = ∑_i c_i ^ p x ^ (p M_{i+1})`. -/
theorem taylorPoly_twist (n : ℕ → κ → ℤ) (c : ℕ → k) (G : k[(κ → ℤ) × ℕ]) (j : ℕ) :
    taylorPoly n c (substT (single (0, p) 1) G) j =
      substT (single (0, p) 1) (taylorPoly (fun i => p • n i) (fun i => c i ^ p) G j) := by
  have hM : ∀ i, arcM (fun i => p • n i) i = p • arcM n i := fun i => by
    simp only [arcM, Finset.smul_sum]
  rw [taylorPoly, taylorPoly, substT_substT, substT_substT]
  congr 1
  rw [substT_single, map_add, arcPart, arcPart, map_sum, add_pow_char, sum_pow_char]
  simp only [substT_single, single_pow, hM, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one,
    one_pow, pow_zero, pow_one, single_mul_single, add_zero, zero_add, Prod.mk_add_mk]
  rw [show (single ((0 : κ → ℤ), 0) (1 : k) : k[(κ → ℤ) × ℕ]) = 1 from rfl, one_mul]

end Twist

/-! ### Theorem 11.47.8: degree two -/

section DegreeTwo

open Polynomial Filter Topology

/-- **Step 1 of the proof of Theorem 11.47.8** (Volume 9 of the handbook). In characteristic
`2`, `(ζ + c) ^ 2 = ζ ^ 2 + c ^ 2` has no term in `ζ`. So the line has no point in the row `1`. -/
theorem coeff_one_X_add_C_sq {R : Type*} [CommRing R] [CharP R 2] (c : R) :
    ((X + C c) ^ 2 : R[X]).coeff 1 = 0 := by
  rw [add_pow_char, Polynomial.coeff_add, coeff_X_pow, ← C_pow, coeff_C]
  simp

/-- **Step 2 of the proof of Theorem 11.47.8, the exponents** (Volume 9 of the handbook). If
`E_j - 2 n_j = B* + 2 M_j`, then `E_j = B* + 2 M_{j+1}`. -/
theorem exponent_rowTwo {κ : Type*} (n : ℕ → κ → ℤ) {E B : κ → ℤ} (j : ℕ)
    (h : E - (2 : ℤ) • n j = B + (2 : ℤ) • arcM n j) : E = B + (2 : ℤ) • arcM n (j + 1) := by
  rw [arcM_succ, smul_add, ← add_assoc, ← h]
  abel

/-- **Step 2 of the proof of Theorem 11.47.8, the residue** (Volume 9 of the handbook). If the
polynomial `u + b ζ ^ 2` of the line vanishes at `c`, then `u = b c ^ 2` in characteristic `2`. -/
theorem eq_mul_sq_of_add_eq_zero {R : Type*} [CommRing R] [CharP R 2] {u b c : R}
    (h : u + b * c ^ 2 = 0) : u = b * c ^ 2 := by
  have h' := eq_neg_of_add_eq_zero_left h
  rwa [CharTwo.neg_eq] at h'

/-- **Step 2 of the proof of Theorem 11.47.8, the row `1`** (Volume 9 of the handbook). If
`β* + γ_j < v` for each `j` and `γ_j → Λ`, then `β* + Λ ≤ v`. With `v = w(a_1)` this is
`w(a_1) ≥ β* + Λ`. -/
theorem add_le_of_forall_lt {γ : ℕ → ℝ} {β v Λ : ℝ} (hγ : Tendsto γ atTop (𝓝 Λ))
    (h : ∀ j, β + γ j < v) : β + Λ ≤ v :=
  le_of_tendsto' (tendsto_const_nhds.add hγ) fun j => (h j).le

/-- **Step 3 of the proof of Theorem 11.47.8** (Volume 9 of the handbook). Taylor's formula is
exact in degree `2`: in characteristic `2`,
`F₀(y + ε) = F₀(y) + a_1 ε + a_2 ε ^ 2` for `F₀ = a_0 + a_1 t + a_2 t ^ 2`. -/
theorem taylor_degree_two {R : Type*} [CommRing R] [CharP R 2] (a₀ a₁ a₂ y ε : R) :
    a₀ + a₁ * (y + ε) + a₂ * (y + ε) ^ 2 = (a₀ + a₁ * y + a₂ * y ^ 2) + a₁ * ε + a₂ * ε ^ 2 := by
  rw [add_pow_char]
  ring

/-- **Step 3 of the proof of Theorem 11.47.8, the cancellation** (Volume 9 of the handbook). The
initial terms `b c_j ^ 2 x ^ E_j` of the first and the last term cancel in characteristic `2`. -/
theorem cancel_char_two {R : Type*} [CommRing R] [CharP R 2] (b c : R) :
    b * c ^ 2 + b * c ^ 2 = 0 :=
  CharTwo.add_self_eq_zero _

variable {κ : Type*}

/-- **Step 5 of the proof of Theorem 11.47.8** (Volume 9 of the handbook). Let
`2 w(a_(1, σ ⊕ ρ*)) + w(σ ⊕ ρ*) ≥ β* + Λ` and `2 w(a_(2, ρ*)) + w(ρ*) = β*`. Then
`λ_σ = x ^ (σ \ ρ*) a_(1, σ ⊕ ρ*) / a_(2, ρ*)` has
`w(λ_σ) ≥ (Λ + w(σ)) / 2`. -/
theorem step_five_bound (w : (κ → ℤ) →+ ℝ) (σ ρ : κ → Fin 2) {β Λ v₁ v₂ : ℝ}
    (h₁ : β + Λ ≤ 2 * v₁ + w (cls (classXor σ ρ))) (h₂ : 2 * v₂ + w (cls ρ) = β) :
    (Λ + w (cls σ)) / 2 ≤ w (cls (classDiff σ ρ)) + v₁ - v₂ := by
  have e := congrArg w (two_smul_cls_classDiff σ ρ)
  rw [map_sub, map_add, map_nsmul, nsmul_eq_mul] at e
  push_cast at e
  linarith

/-- **Step 6 of the proof of Theorem 11.47.8** (Volume 9 of the handbook). If
`A = L + (A' - σ) / 2` and `w(L) ≥ (Λ + w(σ)) / 2`, then `Λ - w(A') ≥ 2 (Λ - w(A))`. -/
theorem step_six (w : (κ → ℤ) →+ ℝ) {Λ : ℝ} {A A' L : κ → ℤ} {σ : κ → Fin 2}
    (hA : (2 : ℤ) • A = (2 : ℤ) • L + A' - cls σ) (hL : (Λ + w (cls σ)) / 2 ≤ w L) :
    2 * (Λ - w A) ≤ Λ - w A' := by
  have e := congrArg w hA
  rw [map_sub, map_add, map_zsmul, map_zsmul] at e
  simp only [zsmul_eq_mul] at e
  push_cast at e
  linarith

/-- **Steps 6 and 7 of the proof of Theorem 11.47.8, the contraction of supports** (Volume 9 of
the handbook). Let `Ex ⊆ ℤ ^ m` be a set of exponents with values in `[γ₀, Λ)`. Let each `A ∈ Ex`
lie in the finite set `T₀`, or be `A = L + (A' - σ) / 2` with `L` in the finite set `Ls`,
`w(L) ≥ (Λ + w(σ)) / 2` and `A' ∈ Ex`. Then `Ex` is finite. In the proof of the theorem `Ex` is
the set of the exponents of `ψ`, `T₀` the exponents of `ψ` that are exponents of `α`, and `Ls` the
exponents `L` of the admissible `λ_σ` with `w(L) < Λ + w(σ) / 2`, a finite set. These are the
facts of Steps 5 and 6, and the conclusion contradicts that `ψ` has infinitely many exponents. -/
theorem finite_of_contraction [Fintype κ] [DecidableEq κ] (w : (κ → ℤ) →+ ℝ) {Λ γ₀ : ℝ}
    (Ex : Set (κ → ℤ)) (T₀ Ls : Finset (κ → ℤ)) (hlow : ∀ A ∈ Ex, γ₀ ≤ w A)
    (hup : ∀ A ∈ Ex, w A < Λ)
    (hstep : ∀ A ∈ Ex, A ∈ T₀ ∨ ∃ σ : κ → Fin 2, ∃ L ∈ Ls, ∃ A' ∈ Ex,
      (2 : ℤ) • A = (2 : ℤ) • L + A' - cls σ ∧ (Λ + w (cls σ)) / 2 ≤ w L) :
    Ex.Finite := by
  have hbound : ∀ S : Finset (κ → ℤ), ∃ C : ℤ, ∀ L ∈ S, ∀ i, |L i| ≤ C := fun S =>
    ⟨∑ L ∈ S, ∑ i, |L i|, fun L hL i =>
      (Finset.single_le_sum (f := fun i => |L i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun L => ∑ i, |L i|)
          (fun L _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hL)⟩
  obtain ⟨C, hC⟩ := hbound Ls
  obtain ⟨C₀, hC₀⟩ := hbound T₀
  obtain ⟨K, hK₀, hK₁⟩ : ∃ K : ℤ, C₀ ≤ K ∧ 2 * C + 1 ≤ K :=
    ⟨max C₀ (2 * C + 1), le_max_left _ _, le_max_right _ _⟩
  have key : ∀ N : ℕ, ∀ A ∈ Ex, Λ - γ₀ < 2 ^ N * (Λ - w A) → ∀ i, |A i| ≤ K := by
    intro N
    induction N with
    | zero =>
      intro A hA h
      have := hlow A hA
      simp only [pow_zero, one_mul] at h
      linarith
    | succ N ih =>
      intro A hA h i
      rcases hstep A hA with hT | ⟨σ, L, hL, A', hA', hEq, hw⟩
      · exact (hC₀ A hT i).trans hK₀
      · have h6 := step_six w hEq hw
        have h' : Λ - γ₀ < 2 ^ N * (Λ - w A') := by
          calc Λ - γ₀ < 2 ^ (N + 1) * (Λ - w A) := h
            _ = 2 ^ N * (2 * (Λ - w A)) := by ring
            _ ≤ 2 ^ N * (Λ - w A') := mul_le_mul_of_nonneg_left h6 (by positivity)
        have hA'i := ih A' hA' h' i
        have hi := congrFun hEq i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cls_apply] at hi
        have hLi := hC L hL i
        have hs0 : (0 : ℤ) ≤ ((σ i : ℕ) : ℤ) := Int.natCast_nonneg _
        have hs1 : ((σ i : ℕ) : ℤ) ≤ 1 := by
          have := (σ i).isLt
          omega
        generalize ((σ i : ℕ) : ℤ) = s at hi hs0 hs1
        rw [abs_le] at hA'i hLi ⊢
        constructor <;> omega
  have hsub : Ex ⊆ Set.Icc (fun _ => -K) (fun _ => K) := by
    intro A hA
    have hpos : 0 < Λ - w A := by linarith [hup A hA]
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((Λ - γ₀) / (Λ - w A)) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ hpos] at hN
    have hb := key N A hA hN
    exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩
  exact (Set.finite_Icc _ _).subset hsub

/-- **Step 7 of the proof of Theorem 11.47.8, the contradiction** (Volume 9 of the handbook).
The exponents `M_{i+1}` of an arc are infinitely many and distinct, so they cannot satisfy the
closure of `finite_of_contraction`. -/
theorem not_injective_of_contraction [Fintype κ] [DecidableEq κ] (w : (κ → ℤ) →+ ℝ) {Λ γ₀ : ℝ}
    (M : ℕ → κ → ℤ) (hM : Function.Injective M) (T₀ Ls : Finset (κ → ℤ))
    (hlow : ∀ i, γ₀ ≤ w (M i)) (hup : ∀ i, w (M i) < Λ)
    (hstep : ∀ i, M i ∈ T₀ ∨ ∃ σ : κ → Fin 2, ∃ L ∈ Ls, ∃ i',
      (2 : ℤ) • M i = (2 : ℤ) • L + M i' - cls σ ∧ (Λ + w (cls σ)) / 2 ≤ w L) : False := by
  have hfin := finite_of_contraction w (Set.range M) T₀ Ls (by rintro _ ⟨i, rfl⟩; exact hlow i)
    (by rintro _ ⟨i, rfl⟩; exact hup i) (by
      rintro _ ⟨i, rfl⟩
      rcases hstep i with h | ⟨σ, L, hL, i', h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨σ, L, hL, M i', ⟨i', rfl⟩, h1, h2⟩)
  exact Set.infinite_range_of_injective hM hfin

end DegreeTwo

/-! ### Example 11.47.10 and Exercises 3 and 6 -/

section Examples

/-- **Example 11.47.10, the exponents** (Volume 9 of the handbook). For `D = (11, 2)` the
exponents `D + 2 M_1, …, D + 2 M_4` of the Pell arc are `(9, 4)`, `(15, 0)`, `(1, 10)` and
`(35, -14)`, and the class of `D` modulo `2` is `ρ* = (1, 0)`. -/
theorem example_exponents :
    ((List.range 4).map fun j => (11 + 2 * (pellM (j + 1)).1, 2 + 2 * (pellM (j + 1)).2)) =
      [(9, 4), (15, 0), (1, 10), (35, -14)] ∧ (11 : ℤ) % 2 = 1 ∧ (2 : ℤ) % 2 = 0 := by
  decide

/-- **Example 11.47.10, the values** (Volume 9 of the handbook). With `w(e_1) = 1` and
`w(e_2) = √2`: `g_0 = 9 + 4 √2 < g_1 = 15 < g_2 = 1 + 10 √2`, and
`w(π(f̂)) = 35 - 14 √2 > Λ = 1 / √2`. -/
theorem example_values :
    9 + 4 * Real.sqrt 2 < 15 ∧ (15 : ℝ) < 1 + 10 * Real.sqrt 2 ∧
      1 / Real.sqrt 2 < 35 - 14 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := by positivity
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [div_lt_iff₀ h0]
  nlinarith

variable {S : Type*} [CommRing S] [CharP S 2]

/-- **Exercise 3, `F_1`** (Volume 9, Section 11.47, of the handbook). With `y_1 = x_1 ^ {-1}` the
substitution `t = x ^ (n_0) (1 + t_1) = y_1 x_2 (1 + t_1)` maps
`F_0 = x_1 ^ 11 x_2 ^ 2 t ^ 2 + x_1 ^ 9 x_2 ^ 4 + x_1 ^ 15 + x_1 x_2 ^ 10` to
`F_1 = x_1 ^ 9 x_2 ^ 4 t_1 ^ 2 + x_1 ^ 15 + x_1 x_2 ^ 10`. -/
theorem exercise3_F₁ {x₁ x₂ y₁ t₁ : S} (h₁ : x₁ * y₁ = 1) :
    x₁ ^ 11 * x₂ ^ 2 * (y₁ * x₂ * (1 + t₁)) ^ 2 + x₁ ^ 9 * x₂ ^ 4 + x₁ ^ 15 + x₁ * x₂ ^ 10 =
      x₁ ^ 9 * x₂ ^ 4 * t₁ ^ 2 + x₁ ^ 15 + x₁ * x₂ ^ 10 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  linear_combination x₁ ^ 9 * x₂ ^ 4 * (1 + t₁) ^ 2 * (x₁ * y₁ + 1) * h₁ +
    x₁ ^ 9 * x₂ ^ 4 * (1 + t₁) * h2

/-- **Exercise 3, `F_2`** (Volume 9, Section 11.47, of the handbook). With `y_2 = x_2 ^ {-1}` the
substitution `t_1 = x ^ (n_1) (1 + t_2) = x_1 ^ 3 y_2 ^ 2 (1 + t_2)` maps `F_1` to
`F_2 = x_1 ^ 15 t_2 ^ 2 + x_1 x_2 ^ 10`. -/
theorem exercise3_F₂ {x₁ x₂ y₂ t₂ : S} (h₂ : x₂ * y₂ = 1) :
    x₁ ^ 9 * x₂ ^ 4 * (x₁ ^ 3 * y₂ ^ 2 * (1 + t₂)) ^ 2 + x₁ ^ 15 + x₁ * x₂ ^ 10 =
      x₁ ^ 15 * t₂ ^ 2 + x₁ * x₂ ^ 10 := by
  have h2 : (2 : S) = 0 := CharTwo.two_eq_zero
  linear_combination x₁ ^ 15 * (1 + t₂) ^ 2 * (x₂ * y₂ + 1) * (x₂ ^ 2 * y₂ ^ 2 + 1) * h₂ +
    x₁ ^ 15 * (1 + t₂) * h2

/-- `n_{j+2} ≡ n_j` modulo `2` for the Pell arc. -/
theorem pellVec_add_two_dvd (j : ℕ) :
    2 ∣ (pellVec (j + 2)).1 - (pellVec j).1 ∧ 2 ∣ (pellVec (j + 2)).2 - (pellVec j).2 := by
  refine ⟨⟨(pellVec j).1 - 2 * (pellVec j).2, ?_⟩, ⟨(pellVec j).2 - (pellVec j).1, ?_⟩⟩ <;>
    simp only [pellVec] <;> ring

/-- `M_{j+4} ≡ M_j` modulo `2` for the Pell arc. -/
theorem pellM_add_four_dvd (j : ℕ) :
    2 ∣ (pellM (j + 4)).1 - (pellM j).1 ∧ 2 ∣ (pellM (j + 4)).2 - (pellM j).2 := by
  have e : pellM (j + 4) = pellM j + pellVec j + pellVec (j + 1) + pellVec (j + 2) +
      pellVec (j + 3) := by
    simp only [pellM, show j + 4 = j + 1 + 1 + 1 + 1 from rfl, Finset.sum_range_succ]
  obtain ⟨⟨d₁, h₁⟩, ⟨e₁, g₁⟩⟩ := pellVec_add_two_dvd j
  obtain ⟨⟨d₂, h₂⟩, ⟨e₂, g₂⟩⟩ := pellVec_add_two_dvd (j + 1)
  rw [e]
  simp only [Prod.fst_add, Prod.snd_add]
  exact ⟨⟨(pellVec j).1 + (pellVec (j + 1)).1 + d₁ + d₂, by linear_combination h₁ + h₂⟩,
    ⟨(pellVec j).2 + (pellVec (j + 1)).2 + e₁ + e₂, by linear_combination g₁ + g₂⟩⟩

/-- **Exercise 6, the period** (Volume 9, Section 11.47, of the handbook). The classes of the
`M_i` of the Pell arc modulo `2` have the period `4`. -/
theorem pellM_mod_two_periodic (N i : ℕ) :
    (pellM (4 * N + i)).1 % 2 = (pellM i).1 % 2 ∧ (pellM (4 * N + i)).2 % 2 = (pellM i).2 % 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 4 * (N + 1) + i = 4 * N + i + 4 := by ring
    obtain ⟨h₁, h₂⟩ := pellM_add_four_dvd (4 * N + i)
    rw [e, ← ih.1, ← ih.2]
    exact ⟨(Int.modEq_iff_dvd.2 h₁).symm, (Int.modEq_iff_dvd.2 h₂).symm⟩

/-- **Exercise 6, the four classes** (Volume 9, Section 11.47, of the handbook). Each of the four
classes of `{0, 1} ^ 2` contains `M_{j+1}` for infinitely many `j`. So `Σ(ψ) = {0, 1} ^ 2`. -/
theorem pellM_class_frequently (v : ℤ × ℤ) (hv : v ∈ [(1, 1), (0, 1), (1, 0), (0, 0)]) (J : ℕ) :
    ∃ j, J ≤ j ∧ ((pellM (j + 1)).1 % 2, (pellM (j + 1)).2 % 2) = v := by
  have hl := pellM_mod_two
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have go : ∀ i, ∃ j, J ≤ j ∧ ((pellM (j + 1)).1 % 2, (pellM (j + 1)).2 % 2) =
      ((pellM (i + 1)).1 % 2, (pellM (i + 1)).2 % 2) := fun i =>
    ⟨4 * J + i, by omega, by
      rw [show 4 * J + i + 1 = 4 * J + (i + 1) by ring, (pellM_mod_two_periodic J (i + 1)).1,
        (pellM_mod_two_periodic J (i + 1)).2]⟩
  rcases hv with rfl | rfl | rfl | rfl
  · exact go 0
  · exact go 1
  · exact go 2
  · exact go 3

/-- **Exercise 6, the doubled arc** (Volume 9, Section 11.47, of the handbook). The doubled Pell
arc `∑_i c_i x ^ (2 M_{i+1})` has the steps `2 n_j ∈ 2 ℤ ^ 2`, so one class, and the bound
`∑_j w(2 n_j) = √2`. -/
theorem hasSum_two_pellVec :
    HasSum (fun j => 2 * (((pellVec j).1 : ℝ) + (pellVec j).2 * Real.sqrt 2)) (Real.sqrt 2) := by
  have h := hasSum_pellVec.mul_left 2
  convert h using 1
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [mul_one_div, eq_div_iff h0, hs]

end Examples

end T7RigidShape

end Singularity
