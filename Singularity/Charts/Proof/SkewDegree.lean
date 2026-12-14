/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# The τ-degree of a skew polynomial

In the cycle exclusion of Lemma AB (item P9 of Statement C, Section 21.3 of Volume 10), the boundary reductions are square matrices over the twisted polynomial ring `R{τ}` of the graded residue ring, with `τ c = c^p τ`. Mathlib models this ring as `SkewPolynomial R`, with the twist given by an action of `Multiplicative ℕ` on `R` and `X * C a = C (φ a) * X`. This file adds the degree in `τ` that the window condition W0 and the frame lemma use.

* `deg f` is the largest exponent of `f`, with `deg 0 = ⊥`, in `WithBot ℕ`.
* `deg_add_le`, `deg_mul_le` and `coeff_mul_of_deg_le`: the degree of a sum is at most the larger degree, the degree of a product at most the sum of the degrees, and the coefficient of the product in the sum of two bounds is the product of the top coefficients, the second one twisted.
* `deg_mul`: over a division ring the degree of a product is the sum of the degrees, since the twist is injective.
* `exists_eq_monomial_add`: a skew polynomial of degree `n` is `c τ^n` plus terms of degree below `n`, with `c ≠ 0`.
* `coeff_smul` and `deg_smul`: a monoid acting on the coefficients acts coefficientwise and keeps the degree over a division ring. `instMulSemiringAction`, a scoped instance, makes this action an action by ring maps when it commutes with the twist, as the ground motions commute with Frobenius.

The ring is a semiring with any twist unless a division ring is named; no characteristic and no perfectness is used.
-/

namespace Singularity.SkewDegree

open SkewPolynomial

variable {R : Type*} [Semiring R]

/-- The degree in `τ` of a skew polynomial: its largest exponent, and `⊥` for `0`. -/
noncomputable def deg (f : SkewPolynomial R) : WithBot ℕ := f.support.max

@[simp] theorem deg_zero : deg (0 : SkewPolynomial R) = ⊥ := by
  simp [deg]

theorem deg_eq_bot_iff {f : SkewPolynomial R} : deg f = ⊥ ↔ f = 0 := by
  rw [deg, Finset.max_eq_bot, support_eq_empty]

theorem le_deg_of_coeff_ne_zero {f : SkewPolynomial R} {n : ℕ} (h : f.coeff n ≠ 0) :
    (n : WithBot ℕ) ≤ deg f :=
  Finset.le_max (mem_support_iff.2 h)

theorem coeff_eq_zero_of_deg_lt {f : SkewPolynomial R} {n : ℕ} (h : deg f < n) :
    f.coeff n = 0 := by
  by_contra hn
  exact (le_deg_of_coeff_ne_zero hn).not_gt h

theorem coeff_ne_zero_of_deg_eq {f : SkewPolynomial R} {n : ℕ} (h : deg f = n) :
    f.coeff n ≠ 0 :=
  mem_support_iff.1 (Finset.mem_of_max h)

/-- The degree is at most `d` exactly when every coefficient above `d` vanishes. -/
theorem deg_le_iff {f : SkewPolynomial R} {d : WithBot ℕ} :
    deg f ≤ d ↔ ∀ m : ℕ, d < m → f.coeff m = 0 := by
  refine ⟨fun h m hm => coeff_eq_zero_of_deg_lt (h.trans_lt hm), fun h => ?_⟩
  refine Finset.max_le fun m hm => ?_
  by_contra hlt
  exact mem_support_iff.1 hm (h m (not_le.1 hlt))

theorem deg_add_le (f g : SkewPolynomial R) : deg (f + g) ≤ max (deg f) (deg g) := by
  refine deg_le_iff.2 fun m hm => ?_
  rw [coeff_add, coeff_eq_zero_of_deg_lt ((le_max_left _ _).trans_lt hm),
    coeff_eq_zero_of_deg_lt ((le_max_right _ _).trans_lt hm), add_zero]

theorem deg_monomial_le (n : ℕ) (a : R) : deg (monomial n a) ≤ n := by
  refine deg_le_iff.2 fun m hm => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hm (lt_irrefl _)
  · rfl

theorem deg_monomial (n : ℕ) {a : R} (ha : a ≠ 0) : deg (monomial n a) = n := by
  refine le_antisymm (deg_monomial_le n a) (le_deg_of_coeff_ne_zero ?_)
  simpa [coeff_monomial] using ha

theorem deg_C_le (a : R) : deg (C a) ≤ 0 := by
  rw [← monomial_zero_left]
  exact deg_monomial_le 0 a

theorem deg_sum_le {ι : Type*} (s : Finset ι) (f : ι → SkewPolynomial R) :
    deg (∑ i ∈ s, f i) ≤ s.sup fun i => deg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (deg_add_le _ _).trans (max_le_max le_rfl ih)

section Neg

variable {S : Type*} [Ring S]

@[simp] theorem deg_neg (f : SkewPolynomial S) : deg (-f) = deg f := by
  simp [deg]

theorem deg_sub_le [MulSemiringAction (Multiplicative ℕ) S] (f g : SkewPolynomial S) :
    deg (f - g) ≤ max (deg f) (deg g) := by
  rw [sub_eq_add_neg, ← deg_neg g]
  exact deg_add_le f (-g)

end Neg

section Mul

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- The coefficients of a product, summed over the antidiagonal. -/
theorem coeff_mul (f g : SkewPolynomial R) (k : ℕ) :
    (f * g).coeff k = ∑ x ∈ Finset.antidiagonal k, f.coeff x.1 * φ^[x.1] (g.coeff x.2) := by
  let e : ℕ × ℕ ≃ Multiplicative ℕ × Multiplicative ℕ := Equiv.prodCongr Multiplicative.ofAdd Multiplicative.ofAdd
  have hs : ∀ {p : Multiplicative ℕ × Multiplicative ℕ},
      p ∈ (Finset.antidiagonal k).map e.toEmbedding ↔ p.1 * p.2 = Multiplicative.ofAdd k := by
    intro p
    rw [Finset.mem_map_equiv, Finset.mem_antidiagonal, ← Multiplicative.toAdd.injective.eq_iff,
      toAdd_mul, toAdd_ofAdd]
    rfl
  rw [SkewPolynomial.coeff, SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset f g _ _ hs,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [φ_iterate_apply]
  rfl

theorem deg_mul_le (f g : SkewPolynomial R) : deg (f * g) ≤ deg f + deg g := by
  refine deg_le_iff.2 fun k hk => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : (x.1 : WithBot ℕ) ≤ deg f
  · by_cases h2 : (x.2 : WithBot ℕ) ≤ deg g
    · exfalso
      have h : ((x.1 + x.2 : ℕ) : WithBot ℕ) ≤ deg f + deg g := by
        push_cast
        exact add_le_add h1 h2
      rw [hx] at h
      exact h.not_gt hk
    · rw [coeff_eq_zero_of_deg_lt (not_le.1 h2), iterate_map_zero, mul_zero]
  · rw [coeff_eq_zero_of_deg_lt (not_le.1 h1), zero_mul]

/-- The coefficient of a product in the sum of two degree bounds is the product of the top
coefficients, the second one twisted. -/
theorem coeff_mul_of_deg_le {f g : SkewPolynomial R} {m n : ℕ} (hf : deg f ≤ m) (hg : deg g ≤ n) :
    (f * g).coeff (m + n) = f.coeff m * φ^[m] (g.coeff n) := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 m with h | h | h
    · have h2 : n < x.2 := by omega
      rw [coeff_eq_zero_of_deg_lt (hg.trans_lt (by exact_mod_cast h2)), iterate_map_zero,
        mul_zero]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [coeff_eq_zero_of_deg_lt (hf.trans_lt (by exact_mod_cast h)), zero_mul]
  · intro h
    exact (h (by simp)).elim

end Mul

section DivisionRing

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℕ) K]

/-- Over a division ring the degree of a product is the sum of the degrees. -/
theorem deg_mul (f g : SkewPolynomial K) : deg (f * g) = deg f + deg g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.1 (mt deg_eq_bot_iff.1 hf)
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.1 (mt deg_eq_bot_iff.1 hg)
  refine le_antisymm (deg_mul_le f g) ?_
  have hmn : deg f + deg g = ((m + n : ℕ) : WithBot ℕ) := by
    rw [← hm, ← hn]
    norm_cast
  rw [hmn]
  refine le_deg_of_coeff_ne_zero ?_
  rw [coeff_mul_of_deg_le hm.ge hn.ge]
  refine mul_ne_zero (coeff_ne_zero_of_deg_eq hm.symm) ?_
  rw [φ_iterate_apply, ← MulSemiringAction.toRingHom_apply, map_ne_zero]
  exact coeff_ne_zero_of_deg_eq hn.symm

theorem deg_C_mul {c : K} (hc : c ≠ 0) (f : SkewPolynomial K) : deg (C c * f) = deg f := by
  rw [deg_mul, ← monomial_zero_left, deg_monomial 0 hc]
  simp

theorem deg_C_mul_X_pow {c : K} (hc : c ≠ 0) (n : ℕ) : deg (C c * X ^ n) = n := by
  rw [C_mul_X_pow_eq_monomial, deg_monomial n hc]

theorem isUnit_C {c : K} (hc : c ≠ 0) : IsUnit (C c : SkewPolynomial K) :=
  ⟨⟨C c, C c⁻¹, by rw [← C_mul, mul_inv_cancel₀ hc, C_1],
    by rw [← C_mul, inv_mul_cancel₀ hc, C_1]⟩, rfl⟩

omit [MulSemiringAction (Multiplicative ℕ) K] in
/-- A skew polynomial of degree `n` is `c τ^n` with `c ≠ 0` plus terms of degree below `n`. -/
theorem exists_eq_monomial_add {f : SkewPolynomial K} {n : ℕ} (hf : deg f = n) :
    ∃ c : K, c ≠ 0 ∧ ∃ r : SkewPolynomial K, f = monomial n c + r ∧ deg r < n := by
  refine ⟨f.coeff n, coeff_ne_zero_of_deg_eq hf, f.erase n, (monomial_add_erase f n).symm, ?_⟩
  have hle : deg (f.erase n) ≤ n := by
    refine deg_le_iff.2 fun m hm => ?_
    rw [coeff_erase]
    split_ifs with h
    · rfl
    · exact coeff_eq_zero_of_deg_lt (hf.trans_lt hm)
  refine lt_of_le_of_ne hle fun h => coeff_ne_zero_of_deg_eq h ?_
  simp

end DivisionRing

section Action

variable {G : Type*} [Monoid G]

/-- A monoid acting on the coefficients acts coefficientwise. -/
theorem coeff_smul [DistribMulAction G R] (g : G) (f : SkewPolynomial R) (n : ℕ) :
    (g • f).coeff n = g • f.coeff n := by
  simp [SkewPolynomial.coeff, SkewMonoidAlgebra.coeff_smul]

/-- An action on a division ring by ring maps keeps the degree. -/
theorem deg_smul {K : Type*} [DivisionRing K] [MulSemiringAction G K] (g : G)
    (f : SkewPolynomial K) : deg (g • f) = deg f := by
  have h : (g • f).support = f.support := by
    ext n
    rw [mem_support_iff, mem_support_iff, coeff_smul, ne_eq, ne_eq,
      ← MulSemiringAction.toRingHom_apply, map_eq_zero]
  rw [deg, deg, h]

variable [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction G R]
  [SMulCommClass G (Multiplicative ℕ) R]

theorem smul_mul_coeffwise (g : G) (f h : SkewPolynomial R) : g • (f * h) = g • f * g • h := by
  ext k
  simp only [coeff_smul, coeff_mul, Finset.smul_sum, smul_mul', φ_iterate_apply, smul_comm g]

omit [SMulCommClass G (Multiplicative ℕ) R] in
theorem smul_one_coeffwise (g : G) : g • (1 : SkewPolynomial R) = 1 := by
  ext k
  rw [coeff_smul, coeff_one]
  split_ifs <;> simp

/-- The coefficientwise action of a monoid acting by ring maps that commute with the twist is an
action by ring maps, as for the ground motions, which commute with Frobenius. -/
noncomputable scoped instance instMulSemiringAction : MulSemiringAction G (SkewPolynomial R) where
  smul_one := smul_one_coeffwise
  smul_mul := smul_mul_coeffwise

end Action

end Singularity.SkewDegree
