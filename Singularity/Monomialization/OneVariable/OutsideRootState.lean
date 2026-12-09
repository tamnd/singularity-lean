/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideRootCount
import Singularity.Monomialization.OneVariable.RootExampleState

/-!
# The new state of the `p`-th root example

Example 16.5.4 of Volume 10 of the handbook, the new state. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `f ∈ Ω` of positive order with rational exponents and coefficients in `k`, transcendental over `l`, `U = x^{1/p}(1 + f)` and `ζ = U^p / x`. The exchanged field is `l' = k(U)`, and the lift of the residual polynomial is `ψ'(Z) = Z - 1`:

* `x` is transcendental over `l'`, since `x` and `U` are algebraically independent over `k` (Example 15.3.8, `transcendental_rootExample`); so `ζ - 1` is transcendental over `l'`, as `x = U^p ζ^{-1}`;
* `l'(ζ)` lies in `k(x, U)`, so it has rational rank `1`, the rational rank of `l'`, and residue field `k`, the residue field of `l'`;
* `|ζ - 1| = |f|^p < 1`.

So `(l', ζ - 1)` is a state. The zero `1` of `ψ'` lies in `l'`, and a zero in `l'` is never in the disc of a state over `l'`; so `pot(l', ζ, ψ') = 0`.

## Main results

* `notMem_disc` and `pot_X_sub_C`: an element `c` of `F` is not in the disc `B_F(U)`, so `pot(F, U, Y - c) = 0`.
* `algebraicIndependent_rootExample` and `transcendental_x_rootExample`: `x` and `U` are algebraically independent over `k`, so `x` is transcendental over `l' = k(U)`.
* `transcendental_div_sub_one_rootExample`: `ζ - 1` is transcendental over `l'`.
* `isState_div_sub_one_rootExample`: `(l', ζ - 1)` is a state.
* `pot_div_rootExample`: `pot(l', ζ, Z - 1) = 0`.

## Choices

As in `OneVariable/RootExampleState.lean`, `k` is any subfield of `κ` and `f` is any series of positive order in `ratSeries k κ`, transcendental over `l`. The field `l'` is `adjoinOne ⊥ U`, and the potential is taken for `ζ` and `ψ'(Z) = Z - 1`, as in the book.

## What is not proved

The ring `R = k[U, ζ_2]_{(U, ζ_2 - f_m^p)}` and the monomial chart `C` of `l(U)` it carries are in `OneVariable/OutsideRootChart.lean`. That `C` is a resolving chart, with monomial denominators and condition (iv) of Definition 15.2.1, is in `OneVariable/OutsideRootResolving.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Charts/Examples/CorankOne.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Disc

variable {F : IntermediateField k (HahnSeries ℝ κ)} {U c : HahnSeries ℝ κ}

/-- An element of `F` is not in the disc `B_F(U)`. -/
theorem notMem_disc (hc : c ∈ F) : c ∉ disc F U := fun h => lt_irrefl _ (h c hc)

/-- Example 16.5.4 of Volume 10: the zero of `Y - c` lies in `F`, so `pot(F, U, Y - c) = 0`. -/
theorem pot_X_sub_C (c : F) : pot F U (X - Polynomial.C c) = 0 := by
  classical
  rw [pot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, roots_X_sub_C,
    Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha
  rw [Multiset.mem_singleton] at ha
  rw [ha]
  exact notMem_disc c.2

end Disc

variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- Example 16.5.4 of Volume 10: `x` and `U` are algebraically independent over `k`, since `x` is transcendental over `k` and `U` over `k(x)`. -/
theorem algebraicIndependent_rootExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    AlgebraicIndependent k fun o : Option Unit => o.elim x fun _ => U := by
  have hxk : Transcendental k x := hx ▸ transcendental_x
  have hUx : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x)) U := by
    have h := transcendental_rootExample hx hU hft
    rw [adjoinOne_bot_eq_adjoin_range, Set.range_const] at h
    rw [Set.range_const]
    exact IntermediateField.transcendental_adjoin_iff.1 h
  have hv : AlgebraicIndependent k fun o : Option Unit => o.elim U fun _ => x :=
    AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hxk, hUx⟩
  have hσ : Function.Injective fun o : Option Unit => o.elim (some ()) fun _ => none := by
    rintro (_ | _) (_ | _) h <;> simp_all
  convert hv.comp _ hσ using 1
  funext o
  rcases o with _ | _ <;> rfl

/-- Example 16.5.4 of Volume 10: `x` is transcendental over `l' = k(U)`. -/
theorem transcendental_x_rootExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U) x := by
  have h := (AlgebraicIndependent.option_iff.1 (algebraicIndependent_rootExample hx hU hft)).2
  rw [Set.range_const] at h
  rw [adjoinOne_bot_eq_adjoin_range, Set.range_const]
  exact IntermediateField.transcendental_adjoin_iff.2 h

/-- Example 16.5.4 of Volume 10: `ζ - 1 = U^p / x - 1` is transcendental over `l' = k(U)`, since `x = U^p ζ^{-1}` is. -/
theorem transcendental_div_sub_one_rootExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U) (U ^ p / x - 1) := by
  intro hζ
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_rootExample hU hf]
    exact (Valuation.ne_zero_iff _).2 (single_ne_zero one_ne_zero))
  have hUa : IsAlgebraic (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U) U :=
    isAlgebraic_algebraMap (⟨U, mem_adjoinOne_self⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U)
  have hxe : x = U ^ p * (U ^ p / x - 1 + 1)⁻¹ := by
    rw [sub_add_cancel, inv_div, mul_div_cancel₀ _ (pow_ne_zero p hU0)]
  refine transcendental_x_rootExample hx hU hft ?_
  rw [hxe]
  exact (hUa.pow p).mul (IsAlgebraic.inv_iff.2 (hζ.add isAlgebraic_one))

/-- **Example 16.5.4 of Volume 10, the new state.** For `x = t`, `U = x^{1/p}(1 + f)` with `f` of positive order, rational exponents and coefficients in `k`, and transcendental over `k(x)`, and `ζ = U^p / x`, `(k(U), ζ - 1)` is a state. -/
theorem isState_div_sub_one_rootExample [hp : Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsState (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U) (U ^ p / x - 1) := by
  set l' := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U
  have hS : ({x, U} : Set (HahnSeries ℝ κ)) ⊆ ratSeries k κ := Set.insert_subset_iff.2
    ⟨hx ▸ x_mem_ratSeries, Set.singleton_subset_iff.2 (mem_ratSeries_rootExample hU hfk)⟩
  have hs0 : single ((p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_rootExample hU hf]
    exact (Valuation.ne_zero_iff _).2 hs0)
  have hUo : U.order ≠ 0 := by
    rw [order_eq_of_absVal_eq hU0 hs0 (absVal_rootExample hU hf), order_single one_ne_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hxM : x ∈ IntermediateField.adjoin k {x, U} :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hUM : U ∈ IntermediateField.adjoin k {x, U} :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hle : adjoinOne l' (U ^ p / x - 1) ≤ IntermediateField.adjoin k {x, U} :=
    adjoinOne_le (adjoinOne_le bot_le hUM)
      (sub_mem (div_mem (pow_mem hUM p) hxM) (one_mem _))
  have hfp : absVal f ^ p < 1 :=
    pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero
  refine ⟨⟨fg_adjoinOne IntermediateField.fg_bot U, U, mem_adjoinOne_self,
    (Valuation.ne_zero_iff _).2 hU0, (absVal_lt_one_rootExample hU hf).ne⟩,
    transcendental_div_sub_one_rootExample hx hU hf hft, ?_, ?_,
    Or.inl (by rwa [absVal_div_sub_one_eq_pow hx hU])⟩
  · exact le_antisymm ((ratRank_le_one_of_le_adjoin hS hle).trans
      (one_le_ratRank mem_adjoinOne_self hU0 hUo)) (ratRank_mono (le_adjoinOne _ _))
  · rw [residueTrdeg_eq_zero_of_le_adjoin hS hle,
      residueTrdeg_eq_zero_of_le_adjoin hS ((le_adjoinOne _ _).trans hle)]

/-- **Example 16.5.4 of Volume 10, the new potential.** The zero `1` of the lift `ψ'(Z) = Z - 1` of the residual polynomial lies in `l' = k(U)`, so `pot(l', ζ, ψ') = 0`. -/
theorem pot_div_rootExample (x U : HahnSeries ℝ κ) (p : ℕ) :
    pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U) (U ^ p / x) (X - 1) = 0 := by
  simpa using pot_X_sub_C (U := U ^ p / x)
    (1 : adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U)

end Singularity.Monomialization
