/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Charts.GaussTuple
import Singularity.Charts.Proof.HenselFunSeriesAdm

/-!
# Small coefficients over a subring of the closed unit ball

For a polynomial `q` over a subring `R` of a subfield `L` of `Ω`, the Gauss norm of radius `1` of
the image of `q` over `L` (`Charts.gaussNorm`) is the largest absolute value of a coefficient. It
is below `1` exactly when `q` has small coefficients, and it is at most `1` when `R` lies in the
closed unit ball. Over a subring of the closed unit ball, a bound on the Gauss norms of generators
bounds the Gauss norm on the ideal they span, the ideal of small elements is the set of elements
of absolute value below `1`, and the ideal of small constants is the ideal of polynomials with
small coefficients.

## Main statements

* `HenselFun.gaussNorm_map_subtype_lt_one_iff`: the Gauss norm of radius `1` is below `1` exactly
  for the polynomials with small coefficients.
* `HenselFun.gaussNorm_map_subtype_le_of_mem_span`: the bound on an ideal from its generators.
* `HenselFun.mem_smallIdeal_iff`: over a subring of the closed unit ball, the ideal of small
  elements is the set of the elements of absolute value below `1`.
* `HenselFun.mem_ballCIdeal_iff`: over a subring of the closed unit ball, the ideal of small
  constants is the ideal of the polynomials with small coefficients.

This is part of item O2 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

section GaussNorm

variable {R : Subring L} {σ : Type*}

theorem gaussNorm_map_subtype_lt_one_iff {q : MvPolynomial σ R} :
    gaussNorm (MvPolynomial.map R.subtype q) 1 < 1 ↔ HasSmallCoeffs q := by
  refine ⟨fun h d => ?_, fun h => ?_⟩
  · have hd := coeff_mul_le_gaussNorm (MvPolynomial.map R.subtype q) 1 d
    simp only [coeff_map, Subring.coe_subtype, Pi.one_apply, one_pow, Finsupp.prod,
      Finset.prod_const_one, mul_one] at hd
    exact hd.trans_lt h
  · unfold gaussNorm
    refine (Finset.sup_lt_iff (by simp)).2 fun d _ => ?_
    simpa only [coeff_map, Subring.coe_subtype, Pi.one_apply, one_pow, Finsupp.prod,
      Finset.prod_const_one, mul_one] using h d

theorem gaussNorm_map_subtype_le_one (hR : ∀ r : R, absVal (((r : R) : L) : Ω) ≤ 1)
    (q : MvPolynomial σ R) : gaussNorm (MvPolynomial.map R.subtype q) 1 ≤ 1 :=
  gaussNorm_le fun d => by
    simpa only [coeff_map, Subring.coe_subtype, Pi.one_apply, one_pow, Finsupp.prod,
      Finset.prod_const_one, mul_one] using hR (q.coeff d)

/-- The bound `δ` on the generators of an ideal holds on the whole ideal. -/
theorem gaussNorm_map_subtype_le_of_mem_span (hR : ∀ r : R, absVal (((r : R) : L) : Ω) ≤ 1)
    {S : Set (MvPolynomial σ R)} {δ : ℝ≥0}
    (hS : ∀ s ∈ S, gaussNorm (MvPolynomial.map R.subtype s) 1 ≤ δ)
    {x : MvPolynomial σ R} (hx : x ∈ Ideal.span S) :
    gaussNorm (MvPolynomial.map R.subtype x) 1 ≤ δ := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact gaussNorm_le fun d => by simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (gaussNorm_add_le _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (gaussNorm_mul_le _ _).trans
      ((mul_le_mul' (gaussNorm_map_subtype_le_one hR a) hx).trans (one_mul δ).le)

end GaussNorm

section SmallIdeal

variable (R : Subring L) (hR : ∀ r : R, absVal (((r : R) : L) : HahnSeries ℝ κ) ≤ 1)

include hR in
/-- Over a subring of the closed unit ball, the ideal `smallIdeal R` consists of the elements of
absolute value `< 1`. -/
theorem mem_smallIdeal_iff {r : R} : r ∈ smallIdeal R ↔ absVal (((r : R) : L) : Ω) < 1 := by
  refine ⟨fun h => ?_, fun h => Ideal.subset_span h⟩
  induction h using Submodule.span_induction with
  | zero => simp
  | smul a x _ hx =>
    rw [smul_eq_mul]
    change absVal ((algebraMap L Ω).comp R.subtype (a * x)) < 1
    rw [map_mul ((algebraMap L Ω).comp R.subtype), map_mul absVal]
    exact (mul_le_of_le_one_left' (hR a)).trans_lt hx
  | add x y _ _ hx hy =>
    rw [Subring.coe_add, IntermediateField.coe_add]
    exact Valuation.map_add_lt _ hx hy
  | mem x hx => exact hx

include hR in
/-- Over a subring of the closed unit ball, the ideal of small constants consists of the
polynomials with small coefficients. -/
theorem mem_ballCIdeal_iff {e : ℕ} {q : MvPolynomial (Fin e) R} :
    q ∈ ballCIdeal R e ↔ HasSmallCoeffs q := by
  rw [ballCIdeal_eq_map R e, mem_map_C_iff]
  exact forall_congr' fun d => mem_smallIdeal_iff R hR

end SmallIdeal

end Singularity.Charts.HenselFun
