/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.LevelZero
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.OutsideRoot

/-!
# The `p`-th root example

Example 15.3.8 of Volume 10 of the handbook. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `f ∈ Ω` of positive order, `U = x^{1/p}(1 + f)` and `ψ = Y^p - x`.

* Every non-zero element of `l` has integer order, while `U` has order `1/p`. So `|U| ∉ |l^×|`, and by Lemma 16.5.1 at `c = 0` the distance `δ = dist(U, l)` is `|U|`, attained at `0`, with `δ^p = |x| ∈ |l^×|` and `δ ∉ |l^×|`. So `δ = |x|^{1/p}`.
* The potential: `ψ = (Y - x^{1/p})^p` has the single zero `x^{1/p}`, of multiplicity `p`, in the disc `B_l(U)`, so `ψ` is an open disc witness of degree `p` and `pot(l, U, ψ) = p`.
* `U^p - x = x f^p`, so `x` is a level `1` approximant, and as `δ` is the distance there is no level `0` approximant: `(x, 1)` is a minimal power approximation of `U` over `l`. The pair `(x^p, 2)` is a level `2` approximant that is not minimal.

## Main results

* `exists_order_eq_intCast_of_mem_adjoinOne`: the elements of `k(x)` have integer order.
* `absVal_not_mem_valueSet_rootExample` and `distance_rootExample`: `|U| ∉ |l^×|` and `δ = |U|`.
* `distance_pow_rootExample`, `distance_eq_rpow_rootExample`, `distance_not_mem_valueSet_rootExample` and `absVal_mem_valueSet_rootExample`: `δ^p = |x|`, `δ = |x|^{1/p}`, `δ ∉ |l^×|` and `|x| ∈ |l^×|`.
* `map_rootExample`, `isOpenDiscWitness_rootExample` and `pot_rootExample`: `ψ = (Y - x^{1/p})^p` over `Ω`, `ψ` is an open disc witness and `pot(l, U, ψ) = p`.
* `isMinimalPowerApproximation_rootExample`, `isPowerApproximant_two_rootExample` and `not_isMinimalPowerApproximation_two_rootExample`: the minimal power approximation `(x, 1)` and the non-example `(x^p, 2)`.

## Choices

The book takes `k` algebraically closed, `l = k(x)` and `f ∈ x k[[x]]` transcendental over `k(x)`. The results here hold for any subfield `k` of `κ` and any `f` of positive order. The field `l` is `adjoinOne ⊥ x`, as in Example 16.4.7. The level `1` approximant gives the witness `Y^p - x` by Remark 16.2.2 (`isOpenDiscWitness_X_pow_sub_C`), which needs `k` of characteristic `p`.

## What is not proved

That `U` is transcendental over `l` and that `(l, U)` is a state, which the book takes from Example 15.1.6, are in `OneVariable/RootExampleState.lean`, for `f` with rational exponents and coefficients in `k`. The degree `p` of `x^{1/p}` over `l^h`, the root degree sum `rds(l, ψ) = p^2`, the measure `μ(l, U, ψ) = (2p, p^2)` and the consequences drawn from Proposition 15.3.7 at the end of the example are in `OneVariable/RootExampleMeasure.lean`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts HahnSeries

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Example 15.3.8 of Volume 10: every non-zero element of `l = k(x)`, `x = t`, has integer order, since `l` lies in the image of the Laurent series `κ((t^ℤ))`. -/
theorem exists_order_eq_intCast_of_mem_adjoinOne {c : HahnSeries ℝ κ}
    (hc : c ∈ adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (single 1 1)) (hc0 : c ≠ 0) :
    ∃ n : ℤ, c.order = n := by
  set φ : HahnSeries ℤ κ →ₐ[k] HahnSeries ℝ κ :=
    embDomainAlgHom (Int.castAddHom ℝ) (by simpa using Int.cast_injective) fun _ _ => by simp
    with hφ
  have hx : single (1 : ℝ) (1 : κ) ∈ φ.fieldRange := by
    refine AlgHom.mem_fieldRange.2 ⟨single 1 1, ?_⟩
    change embDomain _ (single (1 : ℤ) (1 : κ)) = _
    rw [embDomain_single]
    simp
  obtain ⟨d, rfl⟩ := AlgHom.mem_fieldRange.1 (adjoinOne_le bot_le hx hc)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hc0 (map_zero φ)
  refine ⟨d.order, ?_⟩
  have h : (φ d).orderTop = WithTop.map (Int.castAddHom ℝ) d.orderTop :=
    orderTop_embDomain (f := ⟨⟨Int.castAddHom ℝ, by simpa using Int.cast_injective⟩,
      by simp⟩)
  rw [← order_eq_orderTop_of_ne_zero hc0, ← order_eq_orderTop_of_ne_zero hd0, WithTop.map_coe,
    WithTop.coe_inj] at h
  simpa using h

variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- Example 15.3.8 of Volume 10: `|U| = |x^{1/p}|` for `U = x^{1/p}(1 + f)` with `|f| < 1`. -/
theorem absVal_rootExample (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    absVal U = absVal (single ((p : ℝ)⁻¹) (1 : κ)) := by
  rw [hU, map_mul, absVal_one_add_of_absVal_lt_one (absVal_lt_one_of_order_pos hf), mul_one]

/-- Example 15.3.8 of Volume 10: `|U|` is not in `|l^×|` for `l = k(x)`, since `U` has order `1/p` and the elements of `l` have integer order. -/
theorem absVal_not_mem_valueSet_rootExample [hp : Fact p.Prime] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    absVal U ∉ valueSet (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := by
  rintro ⟨c, hc, hc0, hcU⟩
  have hs0 : single ((p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  rw [hx] at hc
  obtain ⟨n, hn⟩ := exists_order_eq_intCast_of_mem_adjoinOne hc hc0
  have h := order_eq_of_absVal_eq hc0 hs0 (hcU.trans (absVal_rootExample hU hf))
  rw [hn, order_single one_ne_zero] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h0 : (0 : ℝ) < n := by
    rw [h]
    exact inv_pos.2 (by linarith)
  have h1 : (n : ℝ) < 1 := by
    rw [h]
    exact inv_lt_one_of_one_lt₀ hp1
  have h0' : (0 : ℤ) < n := Int.cast_pos.1 h0
  have h1' : n < 1 := by exact_mod_cast h1
  omega

/-- Example 15.3.8 of Volume 10: the distance `δ = dist(U, l)` is `|U|`, attained at `c = 0`. -/
theorem distance_rootExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U = absVal U := by
  have h := absVal_sub_eq_distance_of_not_mem_valueSet (c₀ := 0)
    (F := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (U := U) (zero_mem _)
    (by rw [sub_zero]; exact absVal_not_mem_valueSet_rootExample hx hU hf)
  rw [sub_zero] at h
  exact h.symm

/-- Example 15.3.8 of Volume 10: `δ^p = |x|`. -/
theorem distance_pow_rootExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U ^ p = absVal x := by
  rw [distance_rootExample hx hU hf, absVal_pow_eq_absVal hx hU hf]

/-- Example 15.3.8 of Volume 10: `δ = |x|^{1/p}`. -/
theorem distance_eq_rpow_rootExample [hp : Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U =
      absVal x ^ ((p : ℝ)⁻¹) := by
  rw [← distance_pow_rootExample (k := k) hx hU hf, NNReal.pow_rpow_inv_natCast _ hp.out.ne_zero]

/-- Example 15.3.8 of Volume 10: `δ ∉ |l^×|`. -/
theorem distance_not_mem_valueSet_rootExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U ∉
      valueSet (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := by
  rw [distance_rootExample hx hU hf]
  exact absVal_not_mem_valueSet_rootExample hx hU hf

/-- Example 15.3.8 of Volume 10: `δ^p = |x|` lies in `|l^×|`. -/
theorem absVal_mem_valueSet_rootExample (hx : x = single 1 1) :
    absVal x ∈ valueSet (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) :=
  ⟨x, mem_adjoinOne_self, by rw [hx]; exact single_ne_zero one_ne_zero, rfl⟩

/-- Example 15.3.8 of Volume 10: `(x^{1/p})^p = x`. -/
theorem single_inv_pow_rootExample [hp : Fact p.Prime] (hx : x = single 1 1) :
    single ((p : ℝ)⁻¹) (1 : κ) ^ p = x := by
  rw [hx, single_pow, one_pow, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]

/-- Example 15.3.8 of Volume 10: over `Ω`, `ψ = Y^p - x` is `(Y - x^{1/p})^p`. -/
theorem map_rootExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1) :
    (X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ :
        adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x)).map
      (algebraMap _ (HahnSeries ℝ κ)) =
      (X - Polynomial.C (single ((p : ℝ)⁻¹) (1 : κ))) ^ p := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  rw [sub_pow_char, ← Polynomial.C_pow, single_inv_pow_rootExample hx, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  rfl

/-- Example 15.3.8 of Volume 10: the zero `x^{1/p}` of `ψ` lies in the disc `B_l(U)`, since `|U - x^{1/p}| = |x^{1/p} f| < |x^{1/p}| = δ`. -/
theorem absVal_sub_single_inv_lt_rootExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    absVal (U - single ((p : ℝ)⁻¹) 1) <
      distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U := by
  have hs : 0 < absVal (single ((p : ℝ)⁻¹) (1 : κ)) :=
    (Valuation.pos_iff _).2 (single_ne_zero one_ne_zero)
  rw [distance_rootExample hx hU hf, absVal_rootExample hU hf,
    show U - single ((p : ℝ)⁻¹) 1 = single ((p : ℝ)⁻¹) 1 * f by rw [hU]; ring, map_mul]
  exact mul_lt_of_lt_one_right hs (absVal_lt_one_of_order_pos hf)

/-- Example 15.3.8 of Volume 10: the zero `x^{1/p}` of `ψ` lies in the disc `B_l(U)`. -/
theorem single_inv_mem_disc_rootExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    single ((p : ℝ)⁻¹) 1 ∈ disc (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U :=
  fun _ hc => (absVal_sub_single_inv_lt_rootExample hx hU hf).trans_le (distance_le hc)

/-- Example 15.3.8 of Volume 10: `(x, 1)` is a minimal power approximation of `U` over `l`, since `U^p - x = x f^p` and `δ` is the distance. -/
theorem isMinimalPowerApproximation_rootExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    IsMinimalPowerApproximation p (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U) x 1 := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hxpos : 0 < absVal x := (Valuation.pos_iff _).2 hx0
  have hδp := distance_pow_rootExample (k := k) hx hU hf
  refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, ⟨mem_adjoinOne_self, ?_⟩, ?_⟩
  · rw [h0, zero_pow hp.out.ne_zero] at hδp
    exact hxpos.ne hδp
  · rw [pow_one, hδp,
      show U ^ p - x = x * f ^ p by rw [pow_eq_mul_one_add_pow hx hU]; ring, map_mul, map_pow]
    exact mul_lt_of_lt_one_right hxpos
      (pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero)
  · rintro i hi c ⟨hc, hlt⟩
    obtain rfl : i = 0 := by omega
    rw [pow_zero, pow_one, pow_one] at hlt
    exact (distance_le hc).not_gt hlt

/-- Example 15.3.8 of Volume 10, the non-example: `(x^p, 2)` is a level `2` approximant. -/
theorem isPowerApproximant_two_rootExample [Fact p.Prime] [CharP κ p] [ExpChar k p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    IsPowerApproximant p (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U) 2 (x ^ p) :=
  (isMinimalPowerApproximation_rootExample hx hU hf).2.1.pow

/-- Example 15.3.8 of Volume 10, the non-example: `(x^p, 2)` is not a minimal power approximation, since `x` is a level `1` approximant. -/
theorem not_isMinimalPowerApproximation_two_rootExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    ¬ IsMinimalPowerApproximation p (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U) (x ^ p) 2 :=
  fun h => h.2.2 1 one_lt_two x (isMinimalPowerApproximation_rootExample hx hU hf).2.1

/-- Example 15.3.8 of Volume 10: `ψ = Y^p - x` is an open disc witness of degree `p` for `U` over `l`. -/
theorem isOpenDiscWitness_rootExample [Fact p.Prime] [CharP κ p] [ExpChar k p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    IsOpenDiscWitness (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (X ^ p - Polynomial.C ⟨x, mem_adjoinOne_self⟩) := by
  have h := isOpenDiscWitness_X_pow_sub_C
    (isMinimalPowerApproximation_rootExample (k := k) hx hU hf).2.1
  simpa only [pow_one] using h

open scoped Classical in
/-- Example 15.3.8 of Volume 10: `pot(l, U, ψ) = p`, the multiplicity of the zero `x^{1/p}` of `ψ`, which lies in `B_l(U)`. -/
theorem pot_rootExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) :
    pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (X ^ p - Polynomial.C ⟨x, mem_adjoinOne_self⟩) = p := by
  have hr := single_inv_mem_disc_rootExample (k := k) hx hU hf
  rw [pot, map_rootExample hx, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.filter_eq_self.2 fun a ha => (Multiset.eq_of_mem_replicate ha) ▸ hr,
    Multiset.card_replicate]

end Singularity.Monomialization
