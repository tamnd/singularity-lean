/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Rulings.Residue
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.Basic

/-!
# Monomial twists of the valuation (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes the algebraic, valuation and order parts of Lemma 11.63.2, Theorem 11.63.3, Example 11.63.6 and Exercises 1 and 2 of Section 11.63 of Volume 9 of the handbook, "Choosing the valuation and the second order tie".

The field `E = k(x₁, x₂, x₃, t)` of the handbook is the field `K(t)` of rational functions in `t` over the field `K = k(x₁, x₂, x₃)`. The module works with an arbitrary field `K`, with units `x_i` of `K`, and with `E = RatFunc K`. The twist `φ_n` is the automorphism of `K(t)` over `K` with `t ↦ x^n t`.

## Main results

* `polyTwist`, `twist`, `twist_X`, `twist_algebraMap`, `twist_mul`, `twist_one`, `twist_inv` (Lemma 11.63.2, part 1): for each unit `c` of `K` there is an automorphism `φ_c` of `K(t)` over `K` with `φ_c(t) = c t`, and `c ↦ φ_c` is a homomorphism of groups.
* `monoTwist`, `monoTwist_X`, `monoTwist_add`, `monoTwist_neg`, `monoTwist_zero` (Lemma 11.63.2, part 1): the twist `φ_n` by the monomial `x^n`, with `φ_n ∘ φ_n' = φ_(n + n')`, `φ_n⁻¹ = φ_(-n)` and `φ_0 = id`.
* `comap_twist_apply_algebraMap`, `comap_twist_X`, `comap_monoTwist_X`, `range_comap_twist` (Lemma 11.63.2, part 2): the twisted valuation `ν_n = ν ∘ φ_n` agrees with `ν` on `K`, `ν_n(t) = ν(x^n) ν(t)`, and `ν_n` has the same value group as `ν`.
* `twist_a`, `twist_ne_pow_iff` (Lemma 11.63.2, part 3): `φ_c(a) = (x₁^p + x₁)/((c t)^(p^2) - c t)`, and `a` is a `p`-th power if and only if `φ_c(a)` is one.
* `twistValue`, `twistValue_eq`, `twistValue_mem_span_iff`, `twist_bad_iff`, `twist_bad_empty` (Theorem 11.63.3, part 1): `τ_n = ∑ (c_i + n_i) γ_i`, and `τ_n ∈ ℚ γ₁` if and only if `(n₂, n₃) = (-c₂, -c₃)`. With `τ_n > 0` this happens exactly for `n = (n₁, -c₂, -c₃)` with `n₁ > -c₁`.
* `memZInv_add_int` (Lemma 11.63.2, part 2, and Theorem 11.63.3, part 2): the coordinates `c_i + n_i` of `τ_n` lie in `ℤ[1/p]`.
* `exists_good_twist`, `not_mem_line_zero_one` (Theorem 11.63.3, part 4): there is `n = (n₁, n₂, 0)` with `τ_n > 0` and `c₂ + n₂ ≠ 0`, so `τ_n ∉ ℚ γ₁` and the vector `(c₂ + n₂, c₃ + n₃)` does not lie on the line `ℚ (0, 1)`.
* `example_11_63_6_1`, `example_11_63_6_2` (Example 11.63.6): the coordinates of the twists in part 1, and in part 2 the fact that `2/p + n₂ ≠ 0` and that `ℚ ((2 + p n₂)/p, n₃) = ℚ (2 + p n₂, p n₃)`.
* `exercise_11_63_1`, `exercise_11_63_2`, `exercise_11_63_2_line` (Exercises 1 and 2).

## What is not proved

The valuations of Theorem 11.51.5, part 1, the good ring `k[x, t]_(x, t)`, the tie line of Lemma 11.53.1 and the residue field of `ν_n` are not in Lean. The extension of `φ_n` to `E(a^{1/p})` and the transport of good rings and unobstructed steps along `φ_n` (Lemma 11.63.2, part 3, the last two sentences) are not in Lean. Theorem 11.63.3, parts 2 and 3, rest on Lemma 11.53.1, Theorem 11.62.4 and Corollary 11.62.5. The module proves only the coordinates of `τ_n`, which part 2 uses, and the arithmetic of part 4. The tie lines enter through their spanning vectors.
-/

open Polynomial

namespace Singularity

namespace T7ValuationChoice

/-! ### Lemma 11.63.2, part 1: the twists -/

section Twist

variable {K : Type*} [Field K]

/-- The automorphism `q(X) ↦ q(c X)` of the polynomial ring `K[X]`, for a unit `c` of `K`. -/
noncomputable def polyTwistEquiv (c : Kˣ) : K[X] ≃ₐ[K] K[X] :=
  algEquivOfCompEqX (C (c : K) * X) (C ((c⁻¹ : Kˣ) : K) * X)
    (by simp [← C_mul, ← mul_assoc]) (by simp [← C_mul, ← mul_assoc])

theorem polyTwistEquiv_apply (c : Kˣ) (q : K[X]) :
    polyTwistEquiv c q = aeval (C (c : K) * X) q :=
  rfl

/-- **The twists of `K[X]`.** The map `c ↦ (q(X) ↦ q(c X))` is a homomorphism of groups from `Kˣ` to the automorphisms of `K[X]` over `K`. -/
noncomputable def polyTwist : Kˣ →* (K[X] ≃ₐ[K] K[X]) where
  toFun := polyTwistEquiv
  map_one' := by
    refine AlgEquiv.ext fun q => ?_
    rw [polyTwistEquiv_apply, Units.val_one, map_one, one_mul, aeval_X_left_apply]
    rfl
  map_mul' c d := by
    refine AlgEquiv.ext fun q => ?_
    rw [AlgEquiv.mul_apply, polyTwistEquiv_apply, polyTwistEquiv_apply, polyTwistEquiv_apply,
      ← comp_eq_aeval, ← comp_eq_aeval, ← comp_eq_aeval, comp_assoc]
    congr 1
    simp only [mul_comp, C_comp, X_comp, Units.val_mul, C_mul]
    ring

attribute [local instance] IsFractionRing.idem in
/-- **Lemma 11.63.2, part 1, the twists.** For a unit `c` of `K`, `twist c` is the automorphism of `K(t)` over `K` with `t ↦ c t`. The map `c ↦ twist c` is a homomorphism of groups. -/
noncomputable def twist : Kˣ →* (RatFunc K ≃ₐ[K] RatFunc K) :=
  (IsFractionRing.fieldEquivOfAlgEquivHom K (RatFunc K)).comp polyTwist

attribute [local instance] IsFractionRing.idem in
/-- The twist extends the twist of `K[X]`. -/
theorem twist_algebraMap_polynomial (c : Kˣ) (q : K[X]) :
    twist c (algebraMap K[X] (RatFunc K) q) = algebraMap K[X] (RatFunc K) (polyTwistEquiv c q) :=
  IsFractionRing.fieldEquivOfAlgEquiv_algebraMap K (RatFunc K) (RatFunc K) _ q

/-- **Lemma 11.63.2, part 1.** `φ_c(t) = c t`. -/
theorem twist_X (c : Kˣ) :
    twist c RatFunc.X = algebraMap K (RatFunc K) c * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, twist_algebraMap_polynomial, polyTwistEquiv_apply, aeval_X,
    map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- **Lemma 11.63.2, part 1.** `φ_c` is the identity on `K`. -/
theorem twist_algebraMap (c : Kˣ) (y : K) :
    twist c (algebraMap K (RatFunc K) y) = algebraMap K (RatFunc K) y :=
  (twist c).commutes y

/-- **Lemma 11.63.2, part 1.** `φ_c ∘ φ_d = φ_(c d)`. -/
theorem twist_mul (c d : Kˣ) (f : RatFunc K) : twist c (twist d f) = twist (c * d) f := by
  rw [map_mul, AlgEquiv.mul_apply]

/-- **Lemma 11.63.2, part 1.** `φ_1` is the identity. -/
theorem twist_one (f : RatFunc K) : twist (1 : Kˣ) f = f := by
  rw [map_one, AlgEquiv.one_apply]

/-- **Lemma 11.63.2, part 1.** `φ_c⁻¹ = φ_(c⁻¹)`. -/
theorem twist_inv (c : Kˣ) (f : RatFunc K) : twist c⁻¹ (twist c f) = f := by
  rw [twist_mul, inv_mul_cancel, twist_one]

/-- The monomial `x^n = ∏ x_i^(n_i)` as a unit. -/
def monomialUnit {m : ℕ} (x : Fin m → Kˣ) (n : Fin m → ℤ) : Kˣ :=
  ∏ i, x i ^ n i

theorem monomialUnit_add {m : ℕ} (x : Fin m → Kˣ) (n n' : Fin m → ℤ) :
    monomialUnit x (n + n') = monomialUnit x n * monomialUnit x n' := by
  simp only [monomialUnit, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem monomialUnit_zero {m : ℕ} (x : Fin m → Kˣ) : monomialUnit x 0 = 1 := by
  simp [monomialUnit]

theorem monomialUnit_neg {m : ℕ} (x : Fin m → Kˣ) (n : Fin m → ℤ) :
    monomialUnit x (-n) = (monomialUnit x n)⁻¹ := by
  simp only [monomialUnit, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

/-- **The monomial twist `φ_n`** of Lemma 11.63.2: the automorphism of `K(t)` over `K` with `t ↦ x^n t`. -/
noncomputable def monoTwist {m : ℕ} (x : Fin m → Kˣ) (n : Fin m → ℤ) :
    RatFunc K ≃ₐ[K] RatFunc K :=
  twist (monomialUnit x n)

/-- **Lemma 11.63.2, part 1.** `φ_n(t) = x^n t`. -/
theorem monoTwist_X {m : ℕ} (x : Fin m → Kˣ) (n : Fin m → ℤ) :
    monoTwist x n RatFunc.X =
      algebraMap K (RatFunc K) (∏ i, ((x i : K)) ^ n i) * RatFunc.X := by
  rw [monoTwist, twist_X, monomialUnit, Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val]

/-- **Lemma 11.63.2, part 1.** `φ_n ∘ φ_n' = φ_(n + n')`. -/
theorem monoTwist_add {m : ℕ} (x : Fin m → Kˣ) (n n' : Fin m → ℤ) (f : RatFunc K) :
    monoTwist x n (monoTwist x n' f) = monoTwist x (n + n') f := by
  rw [monoTwist, monoTwist, monoTwist, twist_mul, monomialUnit_add]

/-- **Lemma 11.63.2, part 1.** `φ_0` is the identity. -/
theorem monoTwist_zero {m : ℕ} (x : Fin m → Kˣ) (f : RatFunc K) : monoTwist x 0 f = f := by
  rw [monoTwist, monomialUnit_zero, twist_one]

/-- **Lemma 11.63.2, part 1.** `φ_n⁻¹ = φ_(-n)`: `φ_(-n) ∘ φ_n` and `φ_n ∘ φ_(-n)` are the identity. -/
theorem monoTwist_neg {m : ℕ} (x : Fin m → Kˣ) (n : Fin m → ℤ) (f : RatFunc K) :
    monoTwist x (-n) (monoTwist x n f) = f ∧ monoTwist x n (monoTwist x (-n) f) = f := by
  rw [monoTwist_add, monoTwist_add, neg_add_cancel, add_neg_cancel, monoTwist_zero]
  exact ⟨rfl, rfl⟩

end Twist

/-! ### Lemma 11.63.2, part 2: the twisted valuation -/

section Valuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Lemma 11.63.2, part 2.** The twisted valuation `ν_c = ν ∘ φ_c` agrees with `ν` on `K`. So `ν_n(x_i) = ν(x_i)`. -/
theorem comap_twist_apply_algebraMap (v : Valuation (RatFunc K) Γ₀) (c : Kˣ) (y : K) :
    v.comap (twist c : RatFunc K →+* RatFunc K) (algebraMap K (RatFunc K) y) =
      v (algebraMap K (RatFunc K) y) := by
  rw [Valuation.comap_apply]
  exact congrArg v (twist_algebraMap c y)

/-- **Lemma 11.63.2, part 2.** `ν_c(t) = ν(c) ν(t)`. In additive notation this is `ν_n(t) = w(n) + τ`. -/
theorem comap_twist_X (v : Valuation (RatFunc K) Γ₀) (c : Kˣ) :
    v.comap (twist c : RatFunc K →+* RatFunc K) RatFunc.X =
      v (algebraMap K (RatFunc K) c) * v RatFunc.X := by
  rw [Valuation.comap_apply]
  rw [show ((twist c : RatFunc K ≃ₐ[K] RatFunc K) : RatFunc K →+* RatFunc K) RatFunc.X =
      twist c RatFunc.X from rfl, twist_X, map_mul]

/-- **Lemma 11.63.2, part 2, the value of `t`.** `ν_n(t) = ∏ ν(x_i)^(n_i) ν(t)`. -/
theorem comap_monoTwist_X (v : Valuation (RatFunc K) Γ₀) {m : ℕ} (x : Fin m → Kˣ)
    (n : Fin m → ℤ) :
    v.comap (monoTwist x n : RatFunc K →+* RatFunc K) RatFunc.X =
      (∏ i, v (algebraMap K (RatFunc K) (x i)) ^ n i) * v RatFunc.X := by
  rw [Valuation.comap_apply]
  rw [show ((monoTwist x n : RatFunc K ≃ₐ[K] RatFunc K) : RatFunc K →+* RatFunc K) RatFunc.X =
      monoTwist x n RatFunc.X from rfl, monoTwist_X, map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, map_zpow₀]

/-- **Lemma 11.63.2, part 2, the value group.** For each ring automorphism `φ` of a field, the valuation `ν ∘ φ` has the same values as `ν`. So `ν_n` has the value group `Γ` of `ν`. -/
theorem range_comap_twist {E : Type*} [Field E] (v : Valuation E Γ₀) (φ : E ≃+* E) :
    Set.range (v.comap (φ : E →+* E)) = Set.range v := by
  ext g
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨φ y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨φ.symm y, ?_⟩
    rw [Valuation.comap_apply]
    exact congrArg v (φ.apply_symm_apply y)

end Valuation

/-! ### Lemma 11.63.2, part 3: the twisted element -/

section Element

variable {K : Type*} [Field K]

/-- **Lemma 11.63.2, part 3.** `φ_c(a) = (x₁^p + x₁)/((c t)^(p^2) - c t)` for `a = (x₁^p + x₁)/(t^(p^2) - t)`. -/
theorem twist_a (c : Kˣ) (x₁ : K) (p : ℕ) :
    twist c ((algebraMap K (RatFunc K) x₁ ^ p + algebraMap K (RatFunc K) x₁) /
        (RatFunc.X ^ (p ^ 2) - RatFunc.X)) =
      (algebraMap K (RatFunc K) x₁ ^ p + algebraMap K (RatFunc K) x₁) /
        ((algebraMap K (RatFunc K) c * RatFunc.X) ^ (p ^ 2) -
          algebraMap K (RatFunc K) c * RatFunc.X) := by
  rw [map_div₀, map_add, map_pow, twist_algebraMap, map_sub, map_pow, twist_X]

/-- **Lemma 11.63.2, part 3, the `p`-th powers.** For a ring automorphism `φ` of a field, `a` is not a `p`-th power if and only if `φ(a)` is not a `p`-th power. So `X^p - a` is irreducible if and only if `X^p - a_n` is. -/
theorem twist_ne_pow_iff {E : Type*} [Field E] (φ : E ≃+* E) (p : ℕ) (a : E) :
    (∀ b : E, b ^ p ≠ a) ↔ ∀ b : E, b ^ p ≠ φ a := by
  constructor
  · intro h b hb
    refine h (φ.symm b) ?_
    rw [← map_pow, hb, φ.symm_apply_apply]
  · intro h b hb
    exact h (φ b) (by rw [← map_pow, hb])

/-- **Exercise 1 of Section 11.63.** For `p = 3` and `n = (0, 0, 1)` the twisted element is `a_n = (x₁^3 + x₁)/((x₃ t)^9 - x₃ t)`, and `φ_n ∘ φ_(-n)` is the identity. -/
theorem exercise_11_63_1 (x : Fin 3 → Kˣ) (f : RatFunc K) :
    monoTwist x ![0, 0, 1] ((algebraMap K (RatFunc K) (x 0) ^ 3 + algebraMap K (RatFunc K) (x 0)) /
        (RatFunc.X ^ 9 - RatFunc.X)) =
      (algebraMap K (RatFunc K) (x 0) ^ 3 + algebraMap K (RatFunc K) (x 0)) /
        ((algebraMap K (RatFunc K) (x 2) * RatFunc.X) ^ 9 -
          algebraMap K (RatFunc K) (x 2) * RatFunc.X) ∧
      monoTwist x ![0, 0, 1] (monoTwist x (-![0, 0, 1]) f) = f := by
  refine ⟨?_, (monoTwist_neg x _ f).2⟩
  have hm : monomialUnit x ![0, 0, 1] = x 2 := by
    simp [monomialUnit, Fin.prod_univ_three]
  have h := twist_a (monomialUnit x ![0, 0, 1]) (x 0 : K) 3
  rw [hm] at h
  exact h

end Element

/-! ### Theorem 11.63.3: the twisted value of `t` -/

section Values

/-- The value `τ_n = τ + w(n)` of `t` for the twist `ν_n`, where `τ = c₁ γ₁ + c₂ γ₂ + c₃ γ₃` and `w(n) = n₁ γ₁ + n₂ γ₂ + n₃ γ₃`. -/
def twistValue (γ₁ γ₂ γ₃ : ℝ) (c₁ c₂ c₃ : ℚ) (n₁ n₂ n₃ : ℤ) : ℝ :=
  (c₁ • γ₁ + c₂ • γ₂ + c₃ • γ₃) + ((n₁ : ℝ) * γ₁ + (n₂ : ℝ) * γ₂ + (n₃ : ℝ) * γ₃)

/-- **Lemma 11.63.2, part 2.** `τ_n = (c₁ + n₁) γ₁ + (c₂ + n₂) γ₂ + (c₃ + n₃) γ₃`. -/
theorem twistValue_eq (γ₁ γ₂ γ₃ : ℝ) (c₁ c₂ c₃ : ℚ) (n₁ n₂ n₃ : ℤ) :
    twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃ =
      (c₁ + n₁ : ℚ) • γ₁ + (c₂ + n₂ : ℚ) • γ₂ + (c₃ + n₃ : ℚ) • γ₃ := by
  simp only [twistValue, Rat.smul_def, Rat.cast_add, Rat.cast_intCast]
  ring

/-- The elements `m / p^e` of `ℚ`, with `m ∈ ℤ`: the ring `ℤ[1/p]`. -/
def MemZInv (p : ℕ) (c : ℚ) : Prop :=
  ∃ (m : ℤ) (e : ℕ), c = m / (p : ℚ) ^ e

/-- **Lemma 11.63.2, part 2, the coordinates.** If `c ∈ ℤ[1/p]` and `p ≠ 0`, then `c + n ∈ ℤ[1/p]` for each `n ∈ ℤ`. -/
theorem memZInv_add_int {p : ℕ} (hp : p ≠ 0) {c : ℚ} (hc : MemZInv p c) (n : ℤ) :
    MemZInv p (c + n) := by
  obtain ⟨m, e, rfl⟩ := hc
  refine ⟨m + n * p ^ e, e, ?_⟩
  have : ((p : ℚ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  push_cast
  field_simp

variable {γ₁ γ₂ γ₃ : ℝ}

/-- **Theorem 11.63.3, part 1.** Let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`. Then `τ_n ∈ ℚ γ₁` if and only if `c₂ + n₂ = 0` and `c₃ + n₃ = 0`, that is, `(n₂, n₃) = (-c₂, -c₃)`. -/
theorem twistValue_mem_span_iff (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) (c₁ c₂ c₃ : ℚ)
    (n₁ n₂ n₃ : ℤ) :
    twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃ ∈ Submodule.span ℚ {γ₁} ↔
      c₂ + n₂ = 0 ∧ c₃ + n₃ = 0 := by
  constructor
  · intro hmem
    exact T7Rulings.coords_of_mem_span h (twistValue_eq γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃) hmem
  · rintro ⟨h2, h3⟩
    rw [twistValue_eq, h2, h3, zero_smul, zero_smul, add_zero, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self γ₁)

/-- **Theorem 11.63.3, part 1, the bad twists.** Let `γ₁ > 0`, and let `γ₁, γ₂, γ₃` be linearly independent over `ℚ`. Then `τ_n > 0` and `τ_n ∈ ℚ γ₁` if and only if `n₂ = -c₂`, `n₃ = -c₃` and `n₁ > -c₁`. -/
theorem twist_bad_iff (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) (hγ₁ : 0 < γ₁) (c₁ c₂ c₃ : ℚ)
    (n₁ n₂ n₃ : ℤ) :
    (0 < twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃ ∧
        twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃ ∈ Submodule.span ℚ {γ₁}) ↔
      (n₂ : ℚ) = -c₂ ∧ (n₃ : ℚ) = -c₃ ∧ -c₁ < n₁ := by
  rw [twistValue_mem_span_iff h]
  constructor
  · rintro ⟨hpos, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rw [twistValue_eq, h2, h3, zero_smul, zero_smul, add_zero, add_zero, Rat.smul_def] at hpos
    have : (0 : ℝ) < ((c₁ + n₁ : ℚ) : ℝ) := pos_of_mul_pos_left hpos hγ₁.le
    have : (0 : ℚ) < c₁ + n₁ := by exact_mod_cast this
    linarith
  · rintro ⟨h2, h3, h1⟩
    have h2' : c₂ + n₂ = 0 := by rw [h2]; ring
    have h3' : c₃ + n₃ = 0 := by rw [h3]; ring
    refine ⟨?_, h2', h3'⟩
    rw [twistValue_eq, h2', h3', zero_smul, zero_smul, add_zero, add_zero, Rat.smul_def]
    have : (0 : ℚ) < c₁ + n₁ := by linarith
    have : (0 : ℝ) < ((c₁ + n₁ : ℚ) : ℝ) := by exact_mod_cast this
    positivity

/-- **Theorem 11.63.3, part 1, no bad twist.** If `c₂ ∉ ℤ` or `c₃ ∉ ℤ`, then no twist has `τ_n ∈ ℚ γ₁`. -/
theorem twist_bad_empty (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) (c₁ c₂ c₃ : ℚ)
    (hc : (∀ m : ℤ, (m : ℚ) ≠ c₂) ∨ ∀ m : ℤ, (m : ℚ) ≠ c₃) (n₁ n₂ n₃ : ℤ) :
    twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃ ∉ Submodule.span ℚ {γ₁} := by
  rw [twistValue_mem_span_iff h]
  rintro ⟨h2, h3⟩
  rcases hc with hc | hc
  · exact hc (-n₂) (by push_cast; linarith)
  · exact hc (-n₃) (by push_cast; linarith)

/-- **Theorem 11.63.3, part 4, the choice of `n`.** Let `γ₁, γ₂, γ₃ > 0`. There is `n = (n₁, n₂, 0)` with `τ_n > 0` and `c₂ + n₂ ≠ 0`. Take `n₂ = 0` if `c₂ ≠ 0` and `n₂ = 1` otherwise, and `n₁` large. -/
theorem exists_good_twist (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (c₁ c₂ c₃ : ℚ) :
    ∃ n₁ n₂ : ℤ, 0 < twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ 0 ∧ c₂ + n₂ ≠ 0 := by
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℤ, c₂ + n₂ ≠ 0 := by
    by_cases hc : c₂ = 0
    · exact ⟨1, by rw [hc]; norm_num⟩
    · exact ⟨0, by simpa using hc⟩
  obtain ⟨n₁, hn₁⟩ := exists_int_gt
    ((|((c₂ + n₂ : ℚ) : ℝ)| * γ₂ + |(c₃ : ℝ)| * γ₃) / γ₁ - c₁)
  refine ⟨n₁, n₂, ?_, hn₂⟩
  rw [twistValue_eq, Rat.smul_def, Rat.smul_def, Rat.smul_def]
  push_cast
  have h1 : (|((c₂ + n₂ : ℚ) : ℝ)| * γ₂ + |(c₃ : ℝ)| * γ₃) < (c₁ + n₁) * γ₁ := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hγ₁] at hn₁
    linarith
  have h2 : -(|((c₂ + n₂ : ℚ) : ℝ)| * γ₂) ≤ ((c₂ : ℝ) + n₂) * γ₂ := by
    have := neg_abs_le ((c₂ + n₂ : ℚ) : ℝ)
    push_cast at this ⊢
    nlinarith
  have h3 : -(|(c₃ : ℝ)| * γ₃) ≤ ((c₃ : ℝ) + ((0 : ℤ) : ℝ)) * γ₃ := by
    have := neg_abs_le (c₃ : ℝ)
    push_cast
    nlinarith
  push_cast at h3
  linarith

/-- **Theorem 11.63.3, part 4, the line.** A vector `(a, b)` of `ℚ^2` with `a ≠ 0` does not lie on the line `ℚ (0, 1)`. So the tie line `ℓ_n = ℚ (c₂ + n₂, c₃ + n₃)` is not `ℚ (0, 1)` if `c₂ + n₂ ≠ 0`. -/
theorem not_mem_line_zero_one {a b : ℚ} (ha : a ≠ 0) :
    (a, b) ∉ Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} := by
  intro hmem
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
  have := congrArg Prod.fst hq
  simp only [Prod.smul_fst, smul_eq_mul, mul_zero] at this
  exact ha this.symm

/-- **Theorem 11.63.3, part 4.** Let `γ₁, γ₂, γ₃ > 0` be linearly independent over `ℚ`. There is a twist `ν_n` with `τ_n > 0`, `τ_n ∉ ℚ γ₁`, and coordinates `(c₂ + n₂, c₃ + n₃)` off the line `ℚ (0, 1)`. -/
theorem exists_twist_avoiding_tie (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (c₁ c₂ c₃ : ℚ) :
    ∃ n₁ n₂ n₃ : ℤ, 0 < twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃ ∧
      twistValue γ₁ γ₂ γ₃ c₁ c₂ c₃ n₁ n₂ n₃ ∉ Submodule.span ℚ {γ₁} ∧
      (c₂ + n₂, c₃ + n₃) ∉ Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} := by
  obtain ⟨n₁, n₂, hpos, hn₂⟩ := exists_good_twist hγ₁ hγ₂ hγ₃ c₁ c₂ c₃
  refine ⟨n₁, n₂, 0, hpos, ?_, not_mem_line_zero_one hn₂⟩
  rw [twistValue_mem_span_iff h]
  exact fun h' => hn₂ h'.1

end Values

/-! ### Example 11.63.6 and Exercise 2 -/

section Examples

variable {γ₁ γ₂ γ₃ : ℝ}

/-- **Example 11.63.6, part 1.** For `τ = γ₁`, the twist `n = (0, 0, 1)` has `τ_n = γ₁ + γ₃ ∉ ℚ γ₁` with the coordinates `(0, 1)`, and the twist `n = (0, 1, 0)` has `τ_n = γ₁ + γ₂` with the coordinates `(1, 0)`. -/
theorem example_11_63_6_1 (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) :
    twistValue γ₁ γ₂ γ₃ 1 0 0 0 0 1 = γ₁ + γ₃ ∧
      twistValue γ₁ γ₂ γ₃ 1 0 0 0 0 1 ∉ Submodule.span ℚ {γ₁} ∧
      twistValue γ₁ γ₂ γ₃ 1 0 0 0 1 0 = γ₁ + γ₂ ∧
      twistValue γ₁ γ₂ γ₃ 1 0 0 0 1 0 ∉ Submodule.span ℚ {γ₁} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [twistValue]
  · rw [twistValue_mem_span_iff h]
    norm_num
  · simp [twistValue]
  · rw [twistValue_mem_span_iff h]
    norm_num

/-- **Example 11.63.6, part 2.** For `p ≥ 3` and `c₂ = 2/p`, we have `c₂ + n₂ ≠ 0` for each `n₂ ∈ ℤ`. So no twist has `τ_n ∈ ℚ γ₁`. The coordinates `(2/p + n₂, n₃)` and `(2 + p n₂, p n₃)` span the same line of `ℚ^2`. -/
theorem example_11_63_6_2 {p : ℕ} (hp : 3 ≤ p) (n₂ n₃ : ℤ) :
    (2 / p : ℚ) + n₂ ≠ 0 ∧
      Submodule.span ℚ {((2 / p : ℚ) + n₂, (n₃ : ℚ))} =
        Submodule.span ℚ {((2 + p * n₂ : ℚ), (p * n₃ : ℚ))} := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  constructor
  · intro h0
    have h1 : (2 : ℚ) = -(p * n₂) := by
      field_simp at h0
      linarith
    have h2 : (2 : ℤ) = -(p * n₂) := by exact_mod_cast h1
    have h3 : (p : ℤ) ∣ 2 := ⟨-n₂, by linarith⟩
    have h4 : p ∣ 2 := by exact_mod_cast h3
    have := Nat.le_of_dvd two_pos h4
    omega
  · have e : ((2 + p * n₂ : ℚ), (p * n₃ : ℚ)) = (p : ℚ) • ((2 / p : ℚ) + n₂, (n₃ : ℚ)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, smul_eq_mul]
        field_simp
      · simp only [Prod.smul_snd, smul_eq_mul]
    rw [e, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hp0)]

/-- **Exercise 2 of Section 11.63.** Let `τ = 2 γ₁ - γ₂ + 3 γ₃` with `γ₁ > 0` and `γ₁, γ₂, γ₃` linearly independent over `ℚ`. Then `τ_n > 0` and `τ_n ∈ ℚ γ₁` if and only if `n = (n₁, 1, -3)` with `n₁ ≥ -1`. -/
theorem exercise_11_63_2 (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) (hγ₁ : 0 < γ₁) (n₁ n₂ n₃ : ℤ) :
    (0 < twistValue γ₁ γ₂ γ₃ 2 (-1) 3 n₁ n₂ n₃ ∧
        twistValue γ₁ γ₂ γ₃ 2 (-1) 3 n₁ n₂ n₃ ∈ Submodule.span ℚ {γ₁}) ↔
      n₂ = 1 ∧ n₃ = -3 ∧ -1 ≤ n₁ := by
  rw [twist_bad_iff h hγ₁]
  constructor
  · rintro ⟨h2, h3, h1⟩
    refine ⟨by exact_mod_cast (by linarith : (n₂ : ℚ) = 1), by exact_mod_cast h3, ?_⟩
    have : (-2 : ℚ) < n₁ := by linarith
    have : (-2 : ℤ) < n₁ := by exact_mod_cast this
    omega
  · rintro ⟨rfl, rfl, h1⟩
    refine ⟨by norm_num, by norm_num, ?_⟩
    have : (-1 : ℚ) ≤ n₁ := by exact_mod_cast h1
    linarith

/-- **Exercise 2 of Section 11.63, the tie line for `n = 0`.** For `τ = 2 γ₁ - γ₂ + 3 γ₃`, the value `τ` is not in `ℚ γ₁`, and its coordinates `(c₂, c₃) = (-1, 3)` span the tie line `ℓ = ℚ (-1, 3)`, which is not `ℚ (0, 1)`. -/
theorem exercise_11_63_2_line (h : LinearIndependent ℚ ![γ₁, γ₂, γ₃]) :
    twistValue γ₁ γ₂ γ₃ 2 (-1) 3 0 0 0 ∉ Submodule.span ℚ {γ₁} ∧
      ((-1 : ℚ) + ((0 : ℤ) : ℚ), (3 : ℚ) + ((0 : ℤ) : ℚ)) ∉
        Submodule.span ℚ {((0 : ℚ), (1 : ℚ))} := by
  refine ⟨?_, not_mem_line_zero_one (by norm_num)⟩
  rw [twistValue_mem_span_iff h]
  norm_num

end Examples

end T7ValuationChoice

end Singularity
