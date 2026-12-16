/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# The logarithmic derivative bound

Lemma 17.1.4 of Volume 10 of the handbook. Let `C ⊆ Ω` be an algebraically closed subfield and `T ∈ Ω` with `ρ = dist(T, C) > 0`. Then `T` is transcendental over `C`, and the derivation `D = d/dT` of `C(T)` satisfies `ρ |D g| ≤ |g|` for every `g ∈ C(T)`.

The proof of Theorem 17.1.6 applies the bound on a subfield `M(T)` of `C(T)`, with `M ⊆ C`, to a derivation that is only given on `M(T)`. So the derivation statement here is for any subfield `M ⊆ C` and any `k`-derivation `D : M(T) → Ω` that vanishes on `M` and maps `T` to `1`; the book's case is `M = C`.

## Main results

* `transcendental_of_distance_pos`: Lemma 17.1.4, `T` is transcendental over `C`.
* `distance_mul_absVal_aeval_derivative_le`: Lemma 17.1.4 for `g = P(T)`, `ρ |P'(T)| ≤ |P(T)|` for every `P ∈ C[X]`.
* `distance_mul_absVal_derivation_le`: Lemma 17.1.4, `ρ |D g| ≤ |g|` for every `g ∈ M(T)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {C M : IntermediateField k (HahnSeries ℝ κ)} {T : HahnSeries ℝ κ}

/-- Lemma 17.1.4: `T` is transcendental over an algebraically closed subfield `C` when `dist(T, C) > 0`. -/
theorem transcendental_of_distance_pos [IsAlgClosed C] (h : 0 < distance C T) :
    Transcendental C T := by
  intro hT
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C T
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hT.isIntegral))
  rw [← hc] at h
  exact h.not_ge ((distance_le c.2).trans (by simp))

/-- For a product `f = ∏ (X - c_j)` of linear factors with roots `c_j ∈ C`, `dist(T, C) |f'(T)| ≤ |f(T)|`: the step of Lemma 17.1.4 that bounds `f'(T)/f(T) = Σ 1/(T - c_j)` by the ultrametric inequality. -/
theorem distance_mul_absVal_aeval_derivative_prod_le (s : Multiset C) :
    distance C T * absVal (aeval T (derivative (s.map fun c => X - Polynomial.C c).prod)) ≤
      absVal (aeval T (s.map fun c => X - Polynomial.C c).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    have hc : distance C T ≤ absVal (T - (c : HahnSeries ℝ κ)) := distance_le c.2
    simp only [Multiset.map_cons, Multiset.prod_cons, derivative_mul,
      derivative_X, derivative_C, sub_zero, one_mul, map_add, map_mul, map_sub, aeval_X,
      aeval_C, IntermediateField.algebraMap_apply] at ih ⊢
    refine (mul_le_mul_right (Valuation.map_add absVal _ _) _).trans ?_
    rw [mul_max]
    refine max_le (mul_le_mul_left hc _) ?_
    rw [map_mul, mul_left_comm]
    exact mul_le_mul_right ih _

/-- Lemma 17.1.4 for `g = P(T)`: `dist(T, C) |P'(T)| ≤ |P(T)|` for every polynomial `P` over an algebraically closed subfield `C`. -/
theorem distance_mul_absVal_aeval_derivative_le [IsAlgClosed C] (P : C[X]) :
    distance C T * absVal (aeval T (derivative P)) ≤ absVal (aeval T P) := by
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P)),
    derivative_C_mul, map_mul, map_mul, map_mul, map_mul, mul_left_comm]
  exact mul_le_mul_right (distance_mul_absVal_aeval_derivative_prod_le _) _

/-- Lemma 17.1.4 for `g = P(T)` with `P` over a subfield `M` of an algebraically closed subfield `C`: `dist(T, C) |P'(T)| ≤ |P(T)|`. -/
theorem distance_mul_absVal_aeval_derivative_le_of_le [IsAlgClosed C] (hM : M ≤ C) (P : M[X]) :
    distance C T * absVal (aeval T (derivative P)) ≤ absVal (aeval T P) := by
  have key : ∀ Q : M[X],
      aeval T (Q.map (IntermediateField.inclusion hM).toRingHom) = aeval T Q := fun Q => by
    simp only [aeval_def, eval₂_map]
    rfl
  simpa only [derivative_map, key] using
    distance_mul_absVal_aeval_derivative_le (T := T) (P.map (IntermediateField.inclusion hM).toRingHom)

/-- The evaluation `P ↦ P(T)` of polynomials over `M` at `T`, with values in the subfield `M(T)`. -/
noncomputable def evalAdjoinOne (M : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ) :
    M[X] →+* adjoinOne M T :=
  eval₂RingHom (IntermediateField.inclusion (le_adjoinOne M T)).toRingHom
    ⟨T, mem_adjoinOne_self⟩

/-- The value of `evalAdjoinOne M T P` in `Ω` is `P(T)`. -/
theorem coe_evalAdjoinOne (P : M[X]) : (evalAdjoinOne M T P : HahnSeries ℝ κ) = aeval T P := by
  simp only [evalAdjoinOne, coe_eval₂RingHom, aeval_def]
  exact hom_eval₂ P _ (adjoinOne M T).val.toRingHom _

/-- The derivation in Lemma 17.1.4 maps `P(T)` to `P'(T)`: a `k`-derivation `D : M(T) → Ω` that vanishes on `M` and maps `T` to `1` is `d/dT` on polynomials. -/
theorem derivation_evalAdjoinOne (D : Derivation k (adjoinOne M T) (HahnSeries ℝ κ))
    (hD : ∀ c : M, D (IntermediateField.inclusion (le_adjoinOne M T) c) = 0)
    (hT : D ⟨T, mem_adjoinOne_self⟩ = 1) (P : M[X]) :
    D (evalAdjoinOne M T P) = aeval T (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    simp only [evalAdjoinOne, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, hD, hT, smul_zero, add_zero, derivative_monomial, aeval_monomial]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    simp
    ring

/-- Lemma 17.1.4: let `C ⊆ Ω` be algebraically closed, `M ⊆ C` a subfield and `D : M(T) → Ω` a `k`-derivation that vanishes on `M` and maps `T` to `1`. Then `dist(T, C) |D g| ≤ |g|` for every `g ∈ M(T)`. -/
theorem distance_mul_absVal_derivation_le [IsAlgClosed C] (hM : M ≤ C)
    (D : Derivation k (adjoinOne M T) (HahnSeries ℝ κ))
    (hD : ∀ c : M, D (IntermediateField.inclusion (le_adjoinOne M T) c) = 0)
    (hT : D ⟨T, mem_adjoinOne_self⟩ = 1) (g : adjoinOne M T) :
    distance C T * absVal (D g) ≤ absVal (g : HahnSeries ℝ κ) := by
  have hg : (g : HahnSeries ℝ κ) ∈ IntermediateField.adjoin M {T} := by
    have h1 : (Set.range fun _ : Unit => T) = {T} := Set.range_const
    rw [← IntermediateField.mem_restrictScalars k, IntermediateField.restrictScalars_adjoin, ← h1]
    exact g.2
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff M (g : HahnSeries ℝ κ)).1 hg
  by_cases hQ : aeval T Q = 0
  · have hg0 : g = 0 := Subtype.ext <| by
      rw [hPQ, hQ, div_zero, ZeroMemClass.coe_zero]
    rw [hg0, map_zero, map_zero, mul_zero]
    exact zero_le
  have hmul : g * evalAdjoinOne M T Q = evalAdjoinOne M T P := Subtype.ext <| by
    rw [MulMemClass.coe_mul, coe_evalAdjoinOne, coe_evalAdjoinOne, hPQ, div_mul_cancel₀ _ hQ]
  have hD' := congrArg D hmul
  rw [Derivation.leibniz, derivation_evalAdjoinOne D hD hT,
    derivation_evalAdjoinOne D hD hT] at hD'
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, coe_evalAdjoinOne] at hD'
  have hsub : aeval T Q * D g = aeval T (derivative P) - g * aeval T (derivative Q) := by
    rw [← hD']
    ring
  have hP : absVal (aeval T P) = absVal (g : HahnSeries ℝ κ) * absVal (aeval T Q) := by
    rw [← map_mul, hPQ, div_mul_cancel₀ _ hQ]
  have hQpos : 0 < absVal (aeval T Q) := by
    rwa [pos_iff_ne_zero, Ne, map_eq_zero]
  refine le_of_mul_le_mul_left ?_ hQpos
  calc absVal (aeval T Q) * (distance C T * absVal (D g))
      = distance C T * absVal (aeval T Q * D g) := by rw [map_mul]; ring
    _ ≤ distance C T * max (absVal (aeval T (derivative P)))
          (absVal (g : HahnSeries ℝ κ) * absVal (aeval T (derivative Q))) := by
        rw [hsub, ← map_mul, sub_eq_add_neg, ← Valuation.map_neg absVal (_ * _)]
        exact mul_le_mul_right (Valuation.map_add absVal _ _) _
    _ ≤ absVal (aeval T Q) * absVal (g : HahnSeries ℝ κ) := by
        rw [mul_max, mul_left_comm, mul_comm (absVal (aeval T Q))]
        refine max_le ?_ (mul_le_mul_right ?_ _)
        · rw [← hP]
          exact distance_mul_absVal_aeval_derivative_le_of_le hM P
        · exact distance_mul_absVal_aeval_derivative_le_of_le hM Q

end Singularity.Monomialization
