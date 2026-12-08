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
  · rintro ⟨-, C, hC0, hC⟩
    refine ⟨C⁻¹, fun g α => ?_⟩
    choose d hd using fun β => exists_pow_eq_of_mem_pSubring (k := k)
      ((Module.Basis.mk hB.1 hB.2).repr g β).2
    have hg : ∑ β, d β ^ p * pMonomial B β = g := by
      simp only [hd]
      convert sum_pBasis_repr hB g
    have h1 := hC d
    rw [hg] at h1
    rw [le_inv_mul_iff₀ hC0, hv, hv, ← hd]
    refine le_trans ?_ h1
    gcongr
    exact Finset.le_sup (f := fun β => absVal ((d β ^ p * pMonomial B β : L) : HahnSeries ℝ κ))
      (Finset.mem_univ α)

end Singularity.Monomialization
