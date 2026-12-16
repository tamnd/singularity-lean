/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisSeparable
import Singularity.Flows.Bridge
import Singularity.Monomialization.Chart.LogDual

/-!
# The p-th power criterion

Theorem 16.4.6 of Volume 10 of the handbook, the `p`-th power criterion in the thick case: let `l` be a function field over the perfect field `k` whose valuation is thick, `x_1, ..., x_r` a `p`-basis of `l` with thickness constant `C_0`, and `d_i = x_i ∂_i`, where `∂_1, ..., ∂_r` are the derivations dual to the `p`-basis. Then for every `a ∈ l`,

`dist(a, l^p) ≤ C_0⁻¹ max_i |d_i(a)|` and `max_i |d_i(a)| ≤ C_0⁻¹ dist(a, l^p)`,

where `dist(a, l^p) = inf_{b ∈ l} |a - b^p|`.

## Main definitions

* `pPowerDistance l p a`: the distance `dist(a, l^p)` from `a` to the `p`-th powers of `l`.
* `PPowerCriterionIn k κ p`: Theorem 16.4.6 in the big field `Ω = κ((t^ℝ))`.
* `PPowerCriterion k p`: Theorem 16.4.6 over `k`, in every big field `Ω = κ((t^ℝ))` of Proposition 14.1.1.

## Main results

* `pPowerCriterion`: Theorem 16.4.6, `PPowerCriterion k p` for a perfect field `k` of characteristic `p`.
* `IsRegularLocalChart.isPBasis_coordIn`: the last sentence of Theorem 16.4.6, the coordinates `z = (x, y, W)` of a regular local chart of `l`, in particular of a monomial chart, form a `p`-basis of `l`.
* `IsRegularLocalChart.pPowerCriterion_coordIn`: Theorem 16.4.6 for these coordinates.

## Choices

The `p`-basis is a finite set `B ⊆ l`, as in `IsThickValuation`, and the derivations dual to it are a family `D b = ∂_b ∈ Der_k(l)`, `b ∈ B`, with `∂_b(b') = 1` if `b = b'` and `0` otherwise. They are unique, so the statement asks the inequalities for every such family. The maximum over `b ∈ B` is a supremum in `ℝ≥0`. As for `StatementO`, `p` is a parameter, and a theorem that uses `PPowerCriterion k p` assumes `CharP k p` and that `k` is perfect separately.

## Proof

Write `a = ∑_α c_α^p x^α`. The Euler identity gives `x_b ∂_b(a) = ∑_α (α_b c_α)^p x^α`, so thickness bounds each term `c_α^p x^α` with `α_b ≠ 0` by `C_0⁻¹ |x_b ∂_b(a)|`, and `a - c_0^p` is the sum of the terms with `α ≠ 0`. For the second inequality, `∂_b(a) = ∂_b(a - e^p)` for every `e ∈ l`, and the last claim of Theorem 16.4.2 bounds `|x_b ∂_b(a - e^p)|` by `C_0⁻¹ |a - e^p|`.

For the last sentence, the coordinates of a regular local chart are a separating transcendence basis of `l` (Lemma 13.3.3(a), `isTranscendenceBasis_coord` and `isSeparable_adjoin_coord`, the input of Lemma 13.3.6), hence a `p`-basis (Proposition 6.2.5 of Volume 1, `isPBasis_of_algebraicIndependent`). A monomial chart is a regular local chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts Singularity.Algebra
open scoped NNReal

variable (k : Type u) [Field k]

variable {k} in
/-- The distance `dist(a, l^p) = inf_{b ∈ l} |a - b^p|` from `a ∈ l` to the `p`-th powers of `l`, in Theorem 16.4.6. -/
noncomputable def pPowerDistance {κ : Type u} [Field κ] [Algebra k κ]
    (l : IntermediateField k (HahnSeries ℝ κ)) (p : ℕ) (a : l) : ℝ≥0 :=
  ⨅ b : l, absVal ((a - b ^ p : l) : HahnSeries ℝ κ)

open scoped Classical in
/-- Theorem 16.4.6, the `p`-th power criterion in the thick case, in the big field `Ω = κ((t^ℝ))`: let `l` be a function field in `Ω` and `B` a `p`-basis of `l` with thickness constant `C_0`, and let `∂_b`, `b ∈ B`, be the derivations dual to `B`. Then for every `a ∈ l`, `dist(a, l^p) ≤ C_0⁻¹ max_b |b ∂_b(a)|` and `max_b |b ∂_b(a)| ≤ C_0⁻¹ dist(a, l^p)`. -/
def PPowerCriterionIn (κ : Type u) [Field κ] [Algebra k κ] (p : ℕ) : Prop :=
  ∀ l : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn l →
    ∀ (B : Finset l) (C₀ : ℝ≥0), IsPBasis k p B → IsThicknessConstant l p B C₀ →
      ∀ D : B → Derivation k l l, (∀ b b' : B, D b b' = if b = b' then 1 else 0) →
        ∀ a : l,
          pPowerDistance l p a ≤
              C₀⁻¹ * Finset.univ.sup (fun b : B => absVal ((b * D b a : l) : HahnSeries ℝ κ)) ∧
            Finset.univ.sup (fun b : B => absVal ((b * D b a : l) : HahnSeries ℝ κ)) ≤
              C₀⁻¹ * pPowerDistance l p a

/-- Theorem 16.4.6, the `p`-th power criterion in the thick case over the field `k`: `PPowerCriterionIn k κ p` for every algebraically closed `κ ⊇ k` of infinite transcendence degree over `k`, the fields of Proposition 14.1.1. -/
def PPowerCriterion (p : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → PPowerCriterionIn k κ p

variable {k}

open Classical in
/-- Theorem 16.4.6, the `p`-th power criterion in the thick case, over a perfect field `k` of characteristic `p`. -/
theorem pPowerCriterion {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k] :
    PPowerCriterion k p := by
  intro κ _ _ _ l _ B C₀ hB hC D hD a
  have : CharP l p := charP_of_injective_algebraMap (algebraMap k l).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set v := absVal.comap (algebraMap l (HahnSeries ℝ κ))
  set M := Finset.univ.sup (fun b : B => absVal ((b * D b a : l) : HahnSeries ℝ κ))
  have hcast : ∀ n : ℕ, (n : l) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  refine ⟨?_, ?_⟩
  · choose d hd using fun β => exists_pow_eq_of_mem_pSubring (k := k)
      ((Module.Basis.mk hB.1 hB.2).repr a β).2
    have hterm : ∀ α : B → Fin p, α ≠ 0 →
        v (((Module.Basis.mk hB.1 hB.2).repr a α : l) * pMonomial B α) ≤ C₀⁻¹ * M := by
      intro α hα
      obtain ⟨b, hb⟩ := Function.ne_iff.1 hα
      have hsum : ∑ β, (((β b : ℕ) : l) * d β) ^ p * pMonomial B β = b * D b a := by
        rw [mul_derivation_eq_sum_pBasis_repr hB hD]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [mul_pow, hcast, hd, mul_assoc]
      have h1 := hC.2 fun β => ((β b : ℕ) : l) * d β
      beta_reduce at h1
      rw [hsum] at h1
      have hne : ((α b : ℕ) : l) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff l p]
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero fun h => hb (Fin.ext (by simp [h])))
          (α b).2
      have hone : 1 ≤ v ((α b : ℕ) : l) := by
        by_contra hlt
        have hpow : v ((α b : ℕ) : l) ^ (p - 1) = 1 := by
          rw [← map_pow, ← v.map_one]
          congr 1
          refine mul_left_cancel₀ hne ?_
          rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, hcast, mul_one]
        exact (pow_lt_one₀ zero_le (not_le.1 hlt)
          (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).ne hpow
      rw [le_inv_mul_iff₀ hC.1]
      refine le_trans ?_ (h1.trans (Finset.le_sup (f := fun b : B =>
        absVal ((b * D b a : l) : HahnSeries ℝ κ)) (Finset.mem_univ b)))
      gcongr
      refine le_trans ?_ (Finset.le_sup (f := fun β => absVal (((((β b : ℕ) : l) * d β) ^ p *
        pMonomial B β : l) : HahnSeries ℝ κ)) (Finset.mem_univ α))
      show v _ ≤ v ((((α b : ℕ) : l) * d α) ^ p * pMonomial B α)
      rw [mul_pow, hcast, hd, mul_assoc]
      exact (le_mul_of_one_le_left zero_le hone).trans_eq (v.map_mul _ _).symm
    have hzero : pMonomial B (0 : B → Fin p) = 1 := by simp [pMonomial]
    have hsub : a - d 0 ^ p = ∑ α ∈ Finset.univ.erase 0,
        ((Module.Basis.mk hB.1 hB.2).repr a α : l) * pMonomial B α := by
      have ha : ∑ α, ((Module.Basis.mk hB.1 hB.2).repr a α : l) * pMonomial B α = a := by
        convert sum_pBasis_repr hB a
      conv_lhs => rw [← ha, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
      rw [hzero, mul_one, hd, add_sub_cancel_right]
    rw [pPowerDistance]
    refine (ciInf_le (OrderBot.bddBelow _) (d 0)).trans ?_
    show v (a - d 0 ^ p) ≤ _
    rw [hsub]
    exact v.map_sum_le fun α hα => hterm α (Finset.ne_of_mem_erase hα)
  · rw [le_inv_mul_iff₀ hC.1, pPowerDistance]
    refine le_ciInf fun e => ?_
    rw [← le_inv_mul_iff₀ hC.1]
    refine Finset.sup_le fun b _ => ?_
    have he : D b a = D b (a - e ^ p) := by
      rw [map_sub, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, sub_zero]
    rw [he]
    exact hC.absVal_mul_derivation_le hB hD b (a - e ^ p)

namespace IsRegularLocalChart

variable {κ : Type u} [Field κ] [Algebra k κ] {l : IntermediateField k (HahnSeries ℝ κ)}
  {C : Chart k κ} {p : ℕ}

/-- Theorem 16.4.6, last sentence: the coordinates `z = (x, y, W)` of a regular local chart of `l`, in particular of a monomial chart, form a `p`-basis of `l` over `k`, since they are a separating transcendence basis of `l` (Lemma 13.3.3(a)) and Proposition 6.2.5 of Volume 1 applies. -/
theorem isPBasis_coordIn [Fact p.Prime] [CharP k p] [DecidableEq l]
    (hC : IsRegularLocalChart l C) : IsPBasis k p (Finset.univ.image (coordIn hC)) := by
  have : CharP l p := charP_of_injective_algebraMap (algebraMap k l).injective p
  have := isSeparable_adjoin_coordIn hC
  exact isPBasis_of_algebraicIndependent (isTranscendenceBasis_coord hC).1

open scoped Classical in
/-- Theorem 16.4.6 for the coordinates of a regular local chart of `l`, in particular of a monomial chart: if `C_0` is a thickness constant for them and `∂_b` are the dual derivations, then `dist(a, l^p) ≤ C_0⁻¹ max_b |b ∂_b(a)|` and `max_b |b ∂_b(a)| ≤ C_0⁻¹ dist(a, l^p)` for every `a ∈ l`. -/
theorem pPowerCriterion_coordIn [Fact p.Prime] [CharP k p] [PerfectField k]
    (hκ : IsBigFieldConstants k κ) (hl : IsFunctionFieldIn l) (hC : IsRegularLocalChart l C)
    {C₀ : ℝ≥0} (hT : IsThicknessConstant l p (Finset.univ.image (coordIn hC)) C₀)
    (D : Finset.univ.image (coordIn hC) → Derivation k l l)
    (hD : ∀ b b' : Finset.univ.image (coordIn hC), D b b' = if b = b' then 1 else 0) (a : l) :
    pPowerDistance l p a ≤ C₀⁻¹ * Finset.univ.sup
        (fun b : Finset.univ.image (coordIn hC) => absVal ((b * D b a : l) : HahnSeries ℝ κ)) ∧
      Finset.univ.sup
          (fun b : Finset.univ.image (coordIn hC) => absVal ((b * D b a : l) : HahnSeries ℝ κ)) ≤
        C₀⁻¹ * pPowerDistance l p a :=
  pPowerCriterion κ hκ l hl _ C₀ (isPBasis_coordIn hC) hT D hD a

end IsRegularLocalChart

end Singularity.Monomialization
