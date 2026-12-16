/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Thick.Basic

/-!
# Thickness and thickness constants

This file links the thickness of Chapter 18 with Definition 16.4.1 of Part IV of Volume 10. Let `k` be a perfect field of characteristic `p`, let `L` be a subfield of `Ω = HahnSeries ℝ κ` over `k` with the absolute value of `Ω`, and let `B` be a finite `p`-basis of `L` over `k`. Theorem 16.4.2, (i) is equivalent to (vi): `L` has bounded derivations (Definition 17.1.1) exactly when the valuation of `L` is thick for `B` (Definition 16.4.1), that is, `|∑_α c_α^p x^α| ≥ C max_α |c_α^p x^α|` for a constant `C > 0` and all families `(c_α)` in `L`.

The proof is the equivalence of the forms (i) and (iii) of Proposition 18.4.4 (`Singularity.isThick_tfae`). Since `k` is perfect, the ring `k L^p` is `L^p`, so the coordinates of `g ∈ L` in the basis of `p`-monomials are `p`-th powers, and the coordinates of `∑_α c_α^p x^α` are the `c_α^p`.

## Main results

* `Singularity.Monomialization.isThick_iff_isThickValuation`: Theorem 16.4.2, (i) is equivalent to (vi), for a finite `p`-basis.
* `Singularity.Monomialization.IsThicknessConstant.absVal_repr_mul_pMonomial_le`: for a thickness constant `C`, the terms of the expansion `g = ∑_α c_α^p x^α` satisfy `|c_α^p x^α| ≤ C⁻¹ |g|`.
* `Singularity.Monomialization.derivation_eq_pBasisPartial`: the derivations dual to the `p`-basis are the partial derivatives `Singularity.pBasisPartial`.
* `Singularity.Monomialization.mul_derivation_eq_sum_pBasis_repr`: the Euler identity `x_i ∂_i(∑_α c_α x^α) = ∑_α α_i c_α x^α` for the derivations dual to the `p`-basis.
* `Singularity.Monomialization.IsThicknessConstant.absVal_mul_derivation_le`: the last claim of Theorem 16.4.2, `|x_i ∂_i g| ≤ C⁻¹ |g|` for a thickness constant `C`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts Singularity.Algebra
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/-- Over a perfect field `k` of characteristic `p`, every element of `k L^p` is a `p`-th power. -/
theorem exists_pow_eq_of_mem_pSubring [Fact p.Prime] [CharP k p] [PerfectField k] {L : Type*}
    [Field L] [Algebra k L] [CharP L p] {x : L} (hx : x ∈ pSubring (K := L) k p) :
    ∃ d : L, d ^ p = x := by
  have hle : pSubring (K := L) k p ≤ (frobenius L p).range := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · refine RingHom.mem_range.2 ⟨algebraMap k L ((frobeniusEquiv k p).symm c), ?_⟩
      rw [frobenius_def, ← map_pow, frobeniusEquiv_symm_pow_p]
    · exact RingHom.mem_range.2 ⟨a, by rw [frobenius_def]⟩
  obtain ⟨d, hd⟩ := RingHom.mem_range.1 (hle hx)
  exact ⟨d, by rwa [frobenius_def] at hd⟩

/-- The coordinates of `∑_α c_α^p x^α` in the basis of `p`-monomials are the `c_α^p`. -/
theorem pBasis_repr_sum_pow {L : Type*} [Field L] [Algebra k L] {B : Finset L} [DecidableEq B]
    (hB : IsPBasis k p B) (c : (B → Fin p) → L) (α : B → Fin p) :
    ((Module.Basis.mk hB.1 hB.2).repr (∑ β, c β ^ p * pMonomial B β) α : L) = c α ^ p := by
  let d : (B → Fin p) → pSubring (K := L) k p := fun β =>
    ⟨c β ^ p, Subring.subset_closure (Or.inr ⟨c β, rfl⟩)⟩
  have hsum : ∑ β, c β ^ p * pMonomial B β = (Module.Basis.mk hB.1 hB.2).equivFun.symm d := by
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Module.Basis.mk_apply, Subring.smul_def, smul_eq_mul]
  rw [hsum, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
/-- Theorem 16.4.2 of Volume 10, with a thickness constant `C` for the `p`-basis `B` of `L` over a perfect field `k`: the terms of the expansion `g = ∑_α c_α^p x^α` satisfy `|c_α^p x^α| ≤ C⁻¹ |g|`. -/
theorem IsThicknessConstant.absVal_repr_mul_pMonomial_le [Fact p.Prime] [CharP k p]
    [PerfectField k] {L : IntermediateField k (HahnSeries ℝ κ)} {B : Finset L} {C : ℝ≥0}
    (hB : IsPBasis k p B) (hC : IsThicknessConstant L p B C) (g : L) (α : B → Fin p) :
    absVal ((((Module.Basis.mk hB.1 hB.2).repr g α : L) * pMonomial B α : L) :
        HahnSeries ℝ κ) ≤ C⁻¹ * absVal (g : HahnSeries ℝ κ) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  choose d hd using fun β => exists_pow_eq_of_mem_pSubring (k := k)
    ((Module.Basis.mk hB.1 hB.2).repr g β).2
  have hg : ∑ β, d β ^ p * pMonomial B β = g := by
    simp only [hd]
    convert sum_pBasis_repr hB g
  have h1 := hC.2 d
  rw [hg] at h1
  rw [le_inv_mul_iff₀ hC.1, ← hd]
  refine le_trans ?_ h1
  gcongr
  exact Finset.le_sup (f := fun β => absVal ((d β ^ p * pMonomial B β : L) : HahnSeries ℝ κ))
    (Finset.mem_univ α)

/-- The derivations dual to a finite `p`-basis `B` of `L` are the partial derivatives: if `D b b' = 1` for `b = b'` and `D b b' = 0` otherwise, then `D b = ∂_b`. -/
theorem derivation_eq_pBasisPartial {L : Type*} [Field L] [Algebra k L] [CharP L p] [NeZero p]
    {B : Finset L} [DecidableEq B] (hB : IsPBasis k p B) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) (b : B) : D b = pBasisPartial hB b := by
  refine derivation_ext_pBasis hB fun c hc => ?_
  show D b ((⟨c, hc⟩ : B) : L) = pBasisPartial hB b ((⟨c, hc⟩ : B) : L)
  by_cases h : b = ⟨c, hc⟩
  · rw [hD, ite_eq_left h, ← h, pBasisPartial_apply_self]
  · rw [hD, ite_eq_right h, pBasisPartial_apply_of_ne hB (Ne.symm h)]

/-- The Euler identity for the derivations dual to a finite `p`-basis `B` of `L`: if `D b b' = 1` for `b = b'` and `D b b' = 0` otherwise, then `b D_b(g) = ∑_α α_b c_α x^α`, where `g = ∑_α c_α x^α` with `c_α ∈ k L^p`. -/
theorem mul_derivation_eq_sum_pBasis_repr [hp : Fact p.Prime] {L : Type*} [Field L] [Algebra k L]
    [CharP L p] {B : Finset L} [DecidableEq B] (hB : IsPBasis k p B) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) (b : B) (g : L) :
    (b : L) * D b g = ∑ α, ((α b : ℕ) : L) *
      (((Module.Basis.mk hB.1 hB.2).repr g α : L) * pMonomial B α) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [derivation_eq_pBasisPartial hB hD b]
  conv_lhs => rw [← sum_pBasis_repr hB g]
  rw [map_sum, Finset.mul_sum]
  simp only [mul_pBasisPartial_mul_pMonomial]
  convert rfl

open Classical in
/-- Theorem 16.4.2 of Volume 10, the last claim: if `C` is a thickness constant for the `p`-basis `B` of `L` over a perfect field `k`, and `D b`, `b ∈ B`, are the derivations dual to `B`, then `|b D_b(g)| ≤ C⁻¹ |g|` for all `b ∈ B` and `g ∈ L`. -/
theorem IsThicknessConstant.absVal_mul_derivation_le [Fact p.Prime] [CharP k p] [PerfectField k]
    {L : IntermediateField k (HahnSeries ℝ κ)} {B : Finset L} {C : ℝ≥0} (hB : IsPBasis k p B)
    (hC : IsThicknessConstant L p B C) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) (b : B) (g : L) :
    absVal ((b * D b g : L) : HahnSeries ℝ κ) ≤ C⁻¹ * absVal (g : HahnSeries ℝ κ) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  set v := absVal.comap (algebraMap L (HahnSeries ℝ κ))
  have hn : ∀ n : ℕ, v (n : L) ≤ 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih v.map_one.le
  show v (b * D b g) ≤ C⁻¹ * v g
  rw [mul_derivation_eq_sum_pBasis_repr hB hD]
  refine v.map_sum_le fun α _ => ?_
  rw [v.map_mul]
  exact (mul_le_of_le_one_left zero_le (hn _)).trans (hC.absVal_repr_mul_pMonomial_le hB g α)

open Classical in
/-- Theorem 16.4.2 of Volume 10, (i) is equivalent to (vi), for a finite `p`-basis `B` of `L` over a perfect field `k`: `L` has bounded derivations exactly when the valuation of `L` is thick for `B` in the sense of Definition 16.4.1. -/
theorem isThick_iff_isThickValuation [hp : Fact p.Prime] [CharP k p] [PerfectField k]
    {L : IntermediateField k (HahnSeries ℝ κ)} {B : Finset L} (hB : IsPBasis k p B) :
    HasBoundedDerivations L ↔ IsThickValuation L p B := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set v := absVal.comap (algebraMap L (HahnSeries ℝ κ))
  have hv : ∀ x : L, v x = absVal (x : HahnSeries ℝ κ) := fun _ => rfl
  have key : IsThick k v ↔ ∃ C : ℝ≥0, ∀ (g : L) (α : B → Fin p),
      v (((Module.Basis.mk hB.1 hB.2).repr g α : L) * pMonomial B α) ≤ C * v g :=
    (isThick_tfae hB v).out 1 3
  show IsThick k v ↔ _
  rw [key]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨hB, (C + 1)⁻¹, by positivity, fun c => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    refine Finset.sup_le fun α _ => ?_
    have := hC (∑ β, c β ^ p * pMonomial B β) α
    rw [pBasis_repr_sum_pow hB, hv, hv] at this
    exact this.trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
  · rintro ⟨-, C, hC⟩
    exact ⟨C⁻¹, fun g α => hC.absVal_repr_mul_pMonomial_le hB g α⟩

end Singularity.Monomialization
