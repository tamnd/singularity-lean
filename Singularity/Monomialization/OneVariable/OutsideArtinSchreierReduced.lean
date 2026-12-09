/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierCount
import Singularity.Monomialization.OneVariable.OutsideRootState

/-!
# The reduced polynomial and the new state of the ramified Artin-Schreier example

Example 16.5.5 of Volume 10 of the handbook, step 7, the reduced polynomial, and step 10, the new state. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `τ = ∑_{n ≥ 1} x^{-1/p^n}`, `f ∈ Ω` of positive order with rational exponents and coefficients in `k`, transcendental over `l`, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`. Put `x' = x / U`, `ζ = U^p / x^{p-1}`, `l' = k(x')` and `Z_0 = (1 - x'^{p-1})^{-1}`:

* `ψ(U) = x'^{p(p-1)} ζ^{p-1} ψ'(ζ)` for the reduced polynomial `ψ'(Z) = Z(1 - x'^{p-1}) - 1` over `l'`;
* `|x'| = |x|^{1/p} < 1`, so the leading coefficient of `ψ'` has residue `1` and the reduction `Z - 1` of `ψ'` is `-ψ̄'`, for the residual polynomial `ψ̄'(Z) = 1 - Z` of `OneVariable/OutsideArtinSchreierCount.lean`;
* the single zero `Z_0` of `ψ'` lies in `l'`, so `pot(l', ζ, ψ') = 0`;
* `x` and `U` are algebraically independent over `k`, and `k(x', ζ) = k(x, U)`, so `ζ` and `ζ - Z_0` are transcendental over `l'`;
* `l'(ζ - Z_0)` lies in `k(x, U)`, so it has rational rank `1` and residue field `k`, as `l'` does, and `|ζ - Z_0| = |x| |f| < 1`;

so `(l', ζ - Z_0)` is a state. Its measure, for the polynomial `ψ'(Z + Z_0) = (1 - x'^{p-1}) Z`, is `(0, 1)`; in particular `|ζ - Z_0| ≠ 1`, so it is not a unit start.

## Main results

* `pot_C_mul`: `pot(F, U, aφ) = pot(F, U, φ)` for a non-zero constant `a`.
* `artinSchreierReducedPoly`: the reduced polynomial `ψ'` over `l'`.
* `aeval_artinSchreierExamplePoly`: `ψ(U) = x'^{p(p-1)} ζ^{p-1} ψ'(ζ)`.
* `order_div_artinSchreierExample` and `absVal_div_lt_one_artinSchreierExample`: `x'` has order `1/p`, so `|x'| < 1`.
* `reduction_artinSchreierReducedPoly`: the reduction of `ψ'` is `-ψ̄'`.
* `aeval_inv_artinSchreierReducedPoly` and `pot_artinSchreierReducedPoly`: `ψ'(Z_0) = 0` and `pot(l', ζ, ψ') = 0`.
* `algebraicIndependent_artinSchreierExample` and `transcendental_div_artinSchreierExample`: `x` and `U` are algebraically independent over `k`, and `ζ` is transcendental over `l'`.
* `isState_sub_inv_artinSchreierExample`: `(l', ζ - Z_0)` is a state.
* `measure_sub_inv_artinSchreierExample`: its measure is `(0, 1)`.

## Choices

As in `OneVariable/OutsideArtinSchreierState.lean`, `k` is any subfield of `κ` and `f` is any series of positive order in `ratSeries k κ`, transcendental over `l`. The new coordinate is `x' = x / U`, the coordinate of the book for the exchange exponents `A = -1` and `B = 1`, and `l'` is `adjoinOne ⊥ x'`. The measure of the new state is taken for `ψ'(Z + Z_0)`, the polynomial of the recentred state `ζ - Z_0`.

## What is not proved

The ring `R = k[x', ζ_2]_{(x', ζ_2 + f_m)}` of step 9, with the residue `-f_m` of `ζ_2` and the monomial chart of `l(U)` it carries, is in `OneVariable/OutsideArtinSchreierChart.lean`, and the resolving chart in `OneVariable/OutsideArtinSchreierResolving.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Charts/Examples/CorankOne.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The potential does not change when the polynomial is multiplied by a non-zero constant. -/
theorem pot_C_mul {F : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ} {a : F}
    (ha : a ≠ 0) (φ : Polynomial F) : pot F U (Polynomial.C a * φ) = pot F U φ := by
  classical
  rw [pot, pot, Polynomial.map_mul, Polynomial.map_C,
    roots_C_mul _ ((_root_.map_ne_zero (algebraMap F (HahnSeries ℝ κ))).2 ha)]

variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- `1 - x'^{p-1}` lies in `l' = k(x')`. -/
theorem one_sub_pow_mem_adjoinOne (x' : HahnSeries ℝ κ) (n : ℕ) :
    1 - x' ^ n ∈ adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x' :=
  sub_mem (one_mem _) (pow_mem mem_adjoinOne_self _)

variable (k) in
/-- Example 16.5.5 of Volume 10, step 7: the reduced polynomial `ψ'(Z) = Z(1 - x'^{p-1}) - 1` over `l' = k(x')`, for `x' = x / U`. -/
noncomputable def artinSchreierReducedPoly (x U : HahnSeries ℝ κ) (p : ℕ) :
    Polynomial (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U)) :=
  Polynomial.C ⟨1 - (x / U) ^ (p - 1), one_sub_pow_mem_adjoinOne _ _⟩ * X - 1

/-- Example 16.5.5 of Volume 10, step 7: `ψ'(z) = z(1 - x'^{p-1}) - 1`. -/
theorem aeval_artinSchreierReducedPoly (z : HahnSeries ℝ κ) :
    aeval z (artinSchreierReducedPoly k x U p) = z * (1 - (x / U) ^ (p - 1)) - 1 := by
  rw [artinSchreierReducedPoly, map_sub, map_mul, aeval_C, aeval_X, map_one,
    IntermediateField.algebraMap_apply]
  show (1 - (x / U) ^ (p - 1)) * z - 1 = _
  ring

/-- **Example 16.5.5 of Volume 10, step 7, the reduced polynomial.** For `x' = x / U` and `ζ = U^p / x^{p-1}`, `ψ(U) = x'^{p(p-1)} ζ^{p-1} ψ'(ζ)`. -/
theorem aeval_artinSchreierExamplePoly [Fact p.Prime] (hx0 : x ≠ 0) (hU0 : U ≠ 0) :
    aeval U (artinSchreierExamplePoly k x p) = (x / U) ^ (p * (p - 1)) *
      (U ^ p / x ^ (p - 1)) ^ (p - 1) *
        aeval (U ^ p / x ^ (p - 1)) (artinSchreierReducedPoly k x U p) := by
  rw [artinSchreierExamplePoly, map_sub, map_add, map_mul, aeval_X_pow, aeval_X, aeval_C,
    IntermediateField.algebraMap_apply, aeval_artinSchreierReducedPoly]
  show U ^ p - (x ^ (p - 1) * U + x ^ (p - 1)) = _
  rw [← sub_sub, eval_eq_exchanged (pow_mul_div_eq hx0 hU0).symm
    (pow_sub_one_mul_div_eq hx0 hU0).symm]

/-- Example 16.5.5 of Volume 10: `U ≠ 0`. -/
theorem ne_zero_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) : U ≠ 0 :=
  (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_artinSchreierExample hx hU hf]
    exact (Valuation.ne_zero_iff absVal).2 (single_ne_zero one_ne_zero))

/-- Example 16.5.5 of Volume 10, step 6: `x' = x / U` has order `1/p`, that is, `|x'| = |x|^{1/p}`. -/
theorem order_div_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    (x / U).order = (p : ℝ)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 := ne_zero_artinSchreierExample hx hU hf
  have hs0 : single (1 - (p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hUo : U.order = 1 - (p : ℝ)⁻¹ := by
    rw [order_eq_of_absVal_eq hU0 hs0 (absVal_artinSchreierExample hx hU hf),
      order_single one_ne_zero]
  have hxo : x.order = 1 := by
    rw [hx, order_single one_ne_zero]
  have h := HahnSeries.order_mul (div_ne_zero hx0 hU0) hU0
  rw [div_mul_cancel₀ x hU0, hUo, hxo] at h
  linarith

/-- Example 16.5.5 of Volume 10, step 6: `|x'| < 1` for `x' = x / U`. -/
theorem absVal_div_lt_one_artinSchreierExample [hp : Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) : absVal (x / U) < 1 := by
  refine absVal_lt_one_of_order_pos ?_
  rw [order_div_artinSchreierExample hx hU hf]
  exact inv_pos.2 (Nat.cast_pos.2 hp.out.pos)

/-- Example 16.5.5 of Volume 10, step 7: `|x'^{p-1}| < 1`. -/
theorem absVal_pow_div_lt_one_artinSchreierExample [hp : Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal ((x / U) ^ (p - 1)) < 1 := by
  have hp2 := hp.out.two_le
  rw [map_pow]
  exact pow_lt_one₀ (by positivity) (absVal_div_lt_one_artinSchreierExample hx hU hf)
    (by omega)

/-- Example 16.5.5 of Volume 10, step 7: the leading coefficient `1 - x'^{p-1}` of `ψ'` has residue `1`. -/
theorem residue_one_sub_pow_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    residue (1 - (x / U) ^ (p - 1)) = 1 := by
  have h0 : residue (-(x / U) ^ (p - 1)) = 0 := residue_eq_zero_of_absVal_lt_one (by
    rw [Valuation.map_neg]
    exact absVal_pow_div_lt_one_artinSchreierExample hx hU hf)
  rw [sub_eq_add_neg, residue_add, h0, add_zero]
  simp [residue, HahnSeries.coeff_one]

/-- Example 16.5.5 of Volume 10, step 7: `1 - x'^{p-1} ≠ 0`. -/
theorem one_sub_pow_ne_zero_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    1 - (x / U) ^ (p - 1) ≠ 0 := by
  intro h
  have h1 := residue_one_sub_pow_artinSchreierExample hx hU hf
  rw [h] at h1
  simp [residue] at h1

/-- Example 16.5.5 of Volume 10, step 7: the reduction `Z - 1` of `ψ'` is `-ψ̄'`, for the residual polynomial `ψ̄'(Z) = 1 - Z`. -/
theorem reduction_artinSchreierReducedPoly [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    Polynomial.C (residue (1 - (x / U) ^ (p - 1))) * X - 1 =
      -residualPoly (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
        (artinSchreierExamplePoly k x p) U (fun _ => ((p - 1 : ℕ) : ℤ)) p := by
  rw [residue_one_sub_pow_artinSchreierExample hx hU hf, residualPoly_artinSchreierExample hx hU hf,
    map_one, one_mul, neg_sub]

/-- Example 16.5.5 of Volume 10, step 7: `Z_0 = (1 - x'^{p-1})^{-1}` is a zero of `ψ'`. -/
theorem aeval_inv_artinSchreierReducedPoly [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    aeval (1 - (x / U) ^ (p - 1))⁻¹ (artinSchreierReducedPoly k x U p) = 0 := by
  rw [aeval_artinSchreierReducedPoly,
    inv_mul_cancel₀ (one_sub_pow_ne_zero_artinSchreierExample hx hU hf), sub_self]

/-- **Example 16.5.5 of Volume 10, step 7, the new potential.** The zero `Z_0` of `ψ'` lies in `l' = k(x')`, so `pot(l', ζ, ψ') = 0`. -/
theorem pot_artinSchreierReducedPoly [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U)) (U ^ p / x ^ (p - 1))
      (artinSchreierReducedPoly k x U p) = 0 := by
  set a : adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U) :=
    ⟨1 - (x / U) ^ (p - 1), one_sub_pow_mem_adjoinOne _ _⟩
  have ha : a ≠ 0 := by
    intro h
    apply one_sub_pow_ne_zero_artinSchreierExample hx hU hf
    have h' := congrArg Subtype.val h
    rwa [ZeroMemClass.coe_zero] at h'
  have he : artinSchreierReducedPoly k x U p = Polynomial.C a * (X - Polynomial.C a⁻¹) := by
    rw [mul_sub, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1]
    rfl
  rw [he, pot_C_mul ha, pot_X_sub_C]

/-- Example 16.5.5 of Volume 10: `x` and `U` are algebraically independent over `k`, since `x` is transcendental over `k` and `U` over `k(x)`. -/
theorem algebraicIndependent_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    AlgebraicIndependent k fun o : Option Unit => o.elim U fun _ => x := by
  have hxk : Transcendental k x := hx ▸ transcendental_x
  have hUx : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x)) U := by
    have h := transcendental_artinSchreierExample hx hU hft
    rw [adjoinOne_bot_eq_adjoin_range, Set.range_const] at h
    rw [Set.range_const]
    exact IntermediateField.transcendental_adjoin_iff.1 h
  exact AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hxk, hUx⟩

/-- The range of the two-term family `(a, b)` indexed by `Option Unit`. -/
theorem range_optionElim_unit (a b : HahnSeries ℝ κ) :
    Set.range (fun o : Option Unit => o.elim a fun _ => b) = {a, b} := by
  ext w
  simp only [Set.mem_range, Option.exists, Option.elim_none, Option.elim_some, exists_const,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- Example 16.5.5 of Volume 10, step 6: `k(x', ζ) = k(x, U)`, by `x = x'^p ζ` and `U = x'^{p-1} ζ`. -/
theorem adjoin_div_eq_artinSchreierExample [Fact p.Prime] (hx0 : x ≠ 0) (hU0 : U ≠ 0) :
    IntermediateField.adjoin k ({U ^ p / x ^ (p - 1), x / U} : Set (HahnSeries ℝ κ)) =
      IntermediateField.adjoin k {U, x} := by
  set M := IntermediateField.adjoin k ({U, x} : Set (HahnSeries ℝ κ))
  set L := IntermediateField.adjoin k ({U ^ p / x ^ (p - 1), x / U} : Set (HahnSeries ℝ κ))
  have hUM : U ∈ M := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hxM : x ∈ M := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  have hζL : U ^ p / x ^ (p - 1) ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hx'L : x / U ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ (rfl | rfl)
    · exact div_mem (pow_mem hUM _) (pow_mem hxM _)
    · exact div_mem hxM hUM
  · rintro _ (rfl | rfl)
    · have h := mul_mem (pow_mem hx'L (p - 1)) hζL
      rwa [pow_sub_one_mul_div_eq hx0 hU0] at h
    · have h := mul_mem (pow_mem hx'L p) hζL
      rwa [pow_mul_div_eq hx0 hU0] at h

/-- Example 16.5.5 of Volume 10, step 10: `ζ = U^p / x^{p-1}` is transcendental over `l' = k(x')`, since `x'` and `ζ` generate `k(x, U)`, of transcendence degree `2`. -/
theorem transcendental_div_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
      (U ^ p / x ^ (p - 1)) := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 := ne_zero_artinSchreierExample hx hU hf
  have hy : AlgebraicIndependent k
      fun o : Option Unit => o.elim (U ^ p / x ^ (p - 1)) fun _ => x / U := by
    refine algebraicIndependent_of_adjoin_eq (algebraicIndependent_artinSchreierExample hx hU hft)
      ?_
    rw [range_optionElim_unit, range_optionElim_unit]
    exact adjoin_div_eq_artinSchreierExample hx0 hU0
  have h := (AlgebraicIndependent.option_iff.1 hy).2
  rw [Set.range_const] at h
  rw [adjoinOne_bot_eq_adjoin_range, Set.range_const]
  exact IntermediateField.transcendental_adjoin_iff.2 h

/-- Example 16.5.5 of Volume 10: `Z_0 = (1 - x'^{p-1})^{-1}` lies in `l' = k(x')`. -/
theorem inv_mem_artinSchreierExample (x U : HahnSeries ℝ κ) (p : ℕ) :
    (1 - (x / U) ^ (p - 1))⁻¹ ∈ adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U) :=
  inv_mem (one_sub_pow_mem_adjoinOne _ _)

/-- Example 16.5.5 of Volume 10, step 10: `ζ - Z_0` is transcendental over `l' = k(x')`. -/
theorem transcendental_sub_inv_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
      (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) := by
  intro h
  refine transcendental_div_artinSchreierExample hx hU hf hft ?_
  have hZ := isAlgebraic_algebraMap (A := HahnSeries ℝ κ)
    (⟨_, inv_mem_artinSchreierExample x U p⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
  have h' := h.add hZ
  rwa [IntermediateField.algebraMap_apply, sub_add_cancel] at h'

/-- Example 16.5.5 of Volume 10, step 10: `|ζ - Z_0| = |x| |f| < 1`. -/
theorem absVal_sub_inv_lt_one_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) < 1 := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hx1 : absVal x < 1 := by
    rw [hx]
    exact absVal_lt_one_of_order_pos (by rw [order_single one_ne_zero]; exact one_pos)
  have hxτ : absVal (x * artinSchreierRoot κ p) < 1 := by
    rw [map_mul, ← absVal_eq_mul_artinSchreierExample hU hf]
    exact absVal_lt_one_artinSchreierExample hx hU hf
  rw [absVal_sub_inv_artinSchreierExample hx0 (pow_sub_artinSchreierRoot_eq_inv hx) hU hx1 hxτ
    (absVal_lt_one_of_order_pos hf)]
  exact (mul_le_of_le_one_right (by positivity) (absVal_lt_one_of_order_pos hf).le).trans_lt hx1

/-- **Example 16.5.5 of Volume 10, step 10, the new state.** For `x = t`, `U = xτ + xf` with `f` of positive order, rational exponents and coefficients in `k`, and transcendental over `k(x)`, `x' = x / U`, `ζ = U^p / x^{p-1}` and `Z_0 = (1 - x'^{p-1})^{-1}`, `(k(x'), ζ - Z_0)` is a state. -/
theorem isState_sub_inv_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsState (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
      (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) := by
  set l' := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U)
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 := ne_zero_artinSchreierExample hx hU hf
  have hx'0 : x / U ≠ 0 := div_ne_zero hx0 hU0
  have hx'o : (x / U).order ≠ 0 := by
    rw [order_div_artinSchreierExample hx hU hf]
    exact inv_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hS : ({x, U} : Set (HahnSeries ℝ κ)) ⊆ ratSeries k κ := Set.insert_subset_iff.2
    ⟨hx ▸ x_mem_ratSeries,
      Set.singleton_subset_iff.2 (mem_ratSeries_artinSchreierExample hx hU hfk)⟩
  have hxM : x ∈ IntermediateField.adjoin k {x, U} :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hUM : U ∈ IntermediateField.adjoin k {x, U} :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hx'M : x / U ∈ IntermediateField.adjoin k {x, U} := div_mem hxM hUM
  have hle : adjoinOne l' (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) ≤
      IntermediateField.adjoin k {x, U} :=
    adjoinOne_le (adjoinOne_le bot_le hx'M) (sub_mem (div_mem (pow_mem hUM p) (pow_mem hxM _))
      (inv_mem (sub_mem (one_mem _) (pow_mem hx'M _))))
  refine ⟨⟨fg_adjoinOne IntermediateField.fg_bot (x / U), x / U, mem_adjoinOne_self,
    (Valuation.ne_zero_iff _).2 hx'0, (absVal_div_lt_one_artinSchreierExample hx hU hf).ne⟩,
    transcendental_sub_inv_artinSchreierExample hx hU hf hft, ?_, ?_,
    Or.inl (absVal_sub_inv_lt_one_artinSchreierExample hx hU hf)⟩
  · exact le_antisymm ((ratRank_le_one_of_le_adjoin hS hle).trans
      (one_le_ratRank mem_adjoinOne_self hx'0 hx'o)) (ratRank_mono (le_adjoinOne _ _))
  · rw [residueTrdeg_eq_zero_of_le_adjoin hS hle,
      residueTrdeg_eq_zero_of_le_adjoin hS ((le_adjoinOne _ _).trans hle)]

/-- Example 16.5.5 of Volume 10, step 10: recentred at `Z_0`, the reduced polynomial is `ψ'(Z + Z_0) = (1 - x'^{p-1}) Z`. -/
theorem comp_artinSchreierReducedPoly [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    (artinSchreierReducedPoly k x U p).comp
        (X + Polynomial.C ⟨_, inv_mem_artinSchreierExample x U p⟩) =
      Polynomial.C ⟨1 - (x / U) ^ (p - 1), one_sub_pow_mem_adjoinOne _ _⟩ * X := by
  have hab : (⟨1 - (x / U) ^ (p - 1), one_sub_pow_mem_adjoinOne _ _⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U)) *
        ⟨_, inv_mem_artinSchreierExample x U p⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ (one_sub_pow_ne_zero_artinSchreierExample hx hU hf))
  rw [artinSchreierReducedPoly, sub_comp, mul_comp, C_comp, X_comp, one_comp, mul_add,
    ← Polynomial.C_mul, hab, Polynomial.C_1, add_sub_cancel_right]

/-- **Example 16.5.5 of Volume 10, step 10, the measure.** The new state `(l', ζ - Z_0)` with the polynomial `ψ'(Z + Z_0)` has measure `(0, 1)`: the zero `0` lies in `l'`, so the potential is `0`, `|ζ - Z_0| < 1`, and the single zero has degree `1` over `l'^h`. So the new state is not a unit start. -/
theorem measure_sub_inv_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    measure (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
      (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹)
      ((artinSchreierReducedPoly k x U p).comp
        (X + Polynomial.C ⟨_, inv_mem_artinSchreierExample x U p⟩)) = toLex (0, 1) := by
  set a : adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U) :=
    ⟨1 - (x / U) ^ (p - 1), one_sub_pow_mem_adjoinOne _ _⟩
  have ha : a ≠ 0 := by
    intro h
    apply one_sub_pow_ne_zero_artinSchreierExample hx hU hf
    have h' := congrArg Subtype.val h
    rwa [ZeroMemClass.coe_zero] at h'
  have hpot : pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
      (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) X = 0 := by
    simpa using pot_X_sub_C (U := U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹)
      (0 : adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
  have hne := (absVal_sub_inv_lt_one_artinSchreierExample hx hU hf).ne
  rw [comp_artinSchreierReducedPoly hx hU hf, measure, pot_C_mul ha, hpot, rootDegreeSum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    roots_C_mul _ ((_root_.map_ne_zero (algebraMap _ (HahnSeries ℝ κ))).2 ha), roots_X,
    Multiset.map_singleton, Multiset.sum_singleton, minpoly.zero, natDegree_X]
  simp only [hne, ↓reduceIte, mul_zero, add_zero]

end Singularity.Monomialization
