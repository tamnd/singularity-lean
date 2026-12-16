/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Singularity.Flows.Proof.Large.RescaledUltra
import Singularity.Flows.Proof.Large.Residue
import Singularity.Flows.Proof.Wound.LimitFrame

/-!
# Matrices and polynomials over the rescaled ultralimit

This file is part of step ET2 of item F33 (issue #1434). It moves bounded sequences of matrices
and sequences of maps of valued fields into the rescaled ultralimit `Lim w t U` of
`Large/RescaledUltra.lean`.

## Main definitions

* `Singularity.LargeField.Rescaled.evalAt n`: the value at `n` of a sequence of the growth
  subring.
* `Singularity.LargeField.Rescaled.mk`: the quotient map onto the rescaled ultralimit.
* `Singularity.LargeField.Rescaled.growthMatrix A hA`: the matrix over the growth subring of a
  sequence of matrices `A n` whose entries satisfy `w n (A n a l) ≤ C ^ t n` along `U`.
* `Singularity.LargeField.Rescaled.matLim A hA`: its image over the rescaled ultralimit.
* `Singularity.LargeField.Rescaled.toGrowth T hT`: the map from the valuation ring of `v` to the
  growth subring given by maps `T n : E →+* H n` with `w n (T n x) = v x`.
* `Singularity.LargeField.Rescaled.residueLift T hT ht`: the induced map from the residue field
  of `v` to the rescaled ultralimit, when `t n` tends to `0` along `U`.

## Main statements

* `Singularity.LargeField.Rescaled.eq_of_map_evalAt`: two polynomials over the growth subring
  are equal when all their values at `n` are equal.
* `Singularity.LargeField.Rescaled.matLim_mul`, `matLim_inv`: the limit of products and of
  inverses of lower unitriangular matrices.
* `Singularity.LargeField.Rescaled.map_evalAt_map_toGrowth`,
  `map_mk_map_toGrowth`: the two bridges for polynomials over the valuation ring.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology
open scoped NNReal

namespace Singularity.LargeField.Rescaled

universe u

variable {H : ℕ → Type u} [∀ n, Field (H n)] {w : ∀ n, Valuation (H n) ℝ≥0} {t : ℕ → ℝ}
  [hpos : Fact (∀ n, 0 < t n)] {U : Ultrafilter ℕ}

/-- The value at `n` of a sequence of the growth subring. -/
def evalAt (n : ℕ) : growth w t U →+* H n :=
  (Pi.evalRingHom H n).comp (growth w t U).subtype

theorem evalAt_apply (n : ℕ) (x : growth w t U) : evalAt n x = (x : ∀ n, H n) n :=
  rfl

theorem growth_ext {x y : growth w t U} (h : ∀ n, evalAt n x = evalAt n y) : x = y :=
  Subtype.ext (funext h)

/-- The quotient map from the growth subring onto the rescaled ultralimit. -/
abbrev mk : growth w t U →+* Lim w t U :=
  Ideal.Quotient.mk _

/-- Two sequences that agree along `U` have the same image in the rescaled ultralimit. -/
theorem mk_eq_of_eventually_eq {x y : growth w t U}
    (h : ∀ᶠ n in (U : Filter ℕ), evalAt n x = evalAt n y) : mk x = mk y := by
  refine Ideal.Quotient.eq.2 ((mem_infinitesimal w t U).2
    (tendsto_const_nhds.congr' (h.mono fun n hn => (scaled_eq_zero (hpos.out n) ?_).symm)))
  show evalAt n x - evalAt n y = 0
  rw [hn, sub_self]

/-- Two polynomials over the growth subring with the same values at every `n` are equal. -/
theorem eq_of_map_evalAt {σ : Type*} {P Q : MvPolynomial σ (growth w t U)}
    (h : ∀ n, MvPolynomial.map (evalAt n) P = MvPolynomial.map (evalAt n) Q) : P = Q :=
  MvPolynomial.ext _ _ fun s => growth_ext fun n => by
    have := congrArg (fun p => p.coeff s) (h n)
    rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this

section Matrix

variable {ι : Type*}

/-- Two matrices over the growth subring with the same values at every `n` are equal. -/
theorem matrix_eq_of_map_evalAt {M N : Matrix ι ι (growth w t U)}
    (h : ∀ n, M.map (evalAt n) = N.map (evalAt n)) : M = N :=
  Matrix.ext fun a l => growth_ext fun n => congrFun (congrFun (h n) a) l

/-- The matrix over the growth subring of a sequence of matrices whose entries satisfy
`w n (A n a l) ≤ C ^ t n` along `U`. -/
def growthMatrix (A : ∀ n, Matrix ι ι (H n))
    (hA : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n (A n a l) ≤ C ^ t n) :
    Matrix ι ι (growth w t U) :=
  Matrix.of fun a l => ⟨fun n => A n a l, mem_growth_of_le w t U (hA.choose_spec a l)⟩

variable {A B : ∀ n, Matrix ι ι (H n)}
  {hA : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n (A n a l) ≤ C ^ t n}
  {hB : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n (B n a l) ≤ C ^ t n}

theorem evalAt_growthMatrix (n : ℕ) (a l : ι) : evalAt n (growthMatrix A hA a l) = A n a l :=
  rfl

theorem map_evalAt_growthMatrix (n : ℕ) : (growthMatrix A hA).map (evalAt n) = A n :=
  rfl

/-- The limit in the rescaled ultralimit of a bounded sequence of matrices. -/
def matLim (A : ∀ n, Matrix ι ι (H n))
    (hA : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n (A n a l) ≤ C ^ t n) :
    Matrix ι ι (Lim w t U) :=
  (growthMatrix A hA).map mk

theorem matLim_eq : matLim A hA = (growthMatrix A hA).map mk :=
  rfl

omit hpos in
/-- The entries of a product of two bounded sequences of matrices are bounded. -/
theorem exists_bound_mul [Fintype ι] (hA : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ),
    w n (A n a l) ≤ C ^ t n) (hB : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ),
    w n (B n a l) ≤ C ^ t n) :
    ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n ((A n * B n) a l) ≤ C ^ t n := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hB
  refine ⟨C * D, fun a l => ?_⟩
  have h : ∀ᶠ n in (U : Filter ℕ), ∀ k, w n (A n a k) ≤ C ^ t n ∧ w n (B n k l) ≤ D ^ t n :=
    eventually_all.2 fun k => (hC a k).and (hD k l)
  refine h.mono fun n hn => (w n).map_sum_le fun k _ => ?_
  rw [map_mul, NNReal.mul_rpow]
  exact mul_le_mul' (hn k).1 (hn k).2

theorem growthMatrix_mul [Fintype ι]
    {hAB : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n ((A n * B n) a l) ≤ C ^ t n} :
    growthMatrix (fun n => A n * B n) hAB = growthMatrix A hA * growthMatrix B hB :=
  matrix_eq_of_map_evalAt fun n => by
    rw [Matrix.map_mul, map_evalAt_growthMatrix, map_evalAt_growthMatrix,
      map_evalAt_growthMatrix]

theorem matLim_mul [Fintype ι]
    {hAB : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n ((A n * B n) a l) ≤ C ^ t n} :
    matLim (fun n => A n * B n) hAB = matLim A hA * matLim B hB := by
  rw [matLim, growthMatrix_mul (hA := hA) (hB := hB), Matrix.map_mul]
  rfl

end Matrix

section Unitriangular

open Wound

variable {m : ℕ} {A : ∀ n, Matrix (Fin m) (Fin m) (H n)}
  {hA : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n (A n a l) ≤ C ^ t n}

/-- The limit of a sequence of matrices that are lower unitriangular along `U` is lower
unitriangular. -/
theorem isLowerUnitriangular_matLim (h : ∀ᶠ n in (U : Filter ℕ), IsLowerUnitriangular (A n)) :
    IsLowerUnitriangular (matLim A hA) := by
  refine ⟨fun a l hal => ?_, fun a => ?_⟩
  · rw [matLim_eq, Matrix.map_apply, ← map_zero mk]
    exact mk_eq_of_eventually_eq (h.mono fun n hn => (hn.1 hal).trans (map_zero _).symm)
  · rw [matLim_eq, Matrix.map_apply, ← map_one mk]
    exact mk_eq_of_eventually_eq (h.mono fun n hn => (hn.2 a).trans (map_one _).symm)

/-- The inverses of a bounded sequence of lower unitriangular matrices are bounded. -/
theorem exists_bound_inv (hA : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ),
    w n (A n a l) ≤ C ^ t n) (h : ∀ n, IsLowerUnitriangular (A n)) :
    ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n ((A n)⁻¹ a l) ≤ C ^ t n := by
  obtain ⟨C, hC⟩ := hA
  refine ⟨max C 1 ^ m, fun a l => ?_⟩
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ b k, w n (A n b k) ≤ C ^ t n :=
    eventually_all.2 fun b => eventually_all.2 fun k => hC b k
  refine hall.mono fun n hn => ?_
  have ht := (hpos.out n).le
  have hR : 1 ≤ max C 1 ^ t n := NNReal.one_le_rpow (le_max_right _ _) ht
  calc w n ((A n)⁻¹ a l) ≤ (max C 1 ^ t n) ^ m :=
        (h n).valuation_inv_apply_le_pow hR
          (fun b k => (hn b k).trans (NNReal.monotone_rpow_of_nonneg ht (le_max_left _ _))) a l
    _ = (max C 1 ^ m) ^ t n := by
        rw [← NNReal.rpow_natCast, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_mul,
          mul_comm]

/-- The limit of the inverses of a bounded sequence of lower unitriangular matrices is the
inverse of the limit. -/
theorem matLim_inv (h : ∀ n, IsLowerUnitriangular (A n))
    {hA' : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ), w n ((A n)⁻¹ a l) ≤ C ^ t n} :
    matLim (fun n => (A n)⁻¹) hA' = (matLim A hA)⁻¹ := by
  have h1 : growthMatrix A hA * growthMatrix (fun n => (A n)⁻¹) hA' = 1 :=
    matrix_eq_of_map_evalAt fun n => by
      rw [Matrix.map_mul, map_evalAt_growthMatrix, map_evalAt_growthMatrix,
        Matrix.map_one _ (map_zero _) (map_one _), (h n).mul_inv]
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [matLim, matLim, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]

end Unitriangular

section Residue

variable {E : Type*} [Field E] {v : Valuation E ℝ≥0}

/-- The map from the valuation ring of `v` to the growth subring given by maps `T n : E →+* H n`
that carry `v` to `w n`. -/
noncomputable def toGrowth (T : ∀ n, E →+* H n) (hT : ∀ n x, w n (T n x) = v x) :
    v.valuationSubring →+* growth w t U :=
  (RingHom.pi fun n => (T n).comp v.valuationSubring.subtype).codRestrict (growth w t U)
    fun x => mem_growth_of_le w t U (C := 1) (Eventually.of_forall fun n => by
      show w n (T n x) ≤ 1 ^ t n
      rw [NNReal.one_rpow, hT]
      exact (v.mem_valuationSubring_iff _).1 x.2)

variable {T : ∀ n, E →+* H n} {hT : ∀ n x, w n (T n x) = v x}

theorem evalAt_toGrowth (n : ℕ) (x : v.valuationSubring) :
    evalAt n (toGrowth T hT x : growth w t U) = T n x :=
  rfl

/-- An element of the maximal ideal of the valuation ring goes to an infinitesimal when `t n`
tends to `0` along `U`. -/
theorem toGrowth_mem_infinitesimal (ht : Tendsto t U (𝓝 0)) {x : v.valuationSubring}
    (hx : x ∈ IsLocalRing.maximalIdeal v.valuationSubring) :
    (toGrowth T hT x : growth w t U) ∈ infinitesimal w t U := by
  rw [ValuationSubring.valuation_lt_one_iff,
    ← v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one] at hx
  have h0 : Tendsto (fun s : ℝ => v x ^ s) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simp only [NNReal.coe_rpow, NNReal.coe_zero]
    exact tendsto_rpow_atTop_of_base_lt_one _ (neg_one_lt_zero.trans_le (v x).coe_nonneg) (NNReal.coe_lt_one.2 hx)
  have hinv : Tendsto (fun n => (t n)⁻¹) U atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => hpos.out n⟩)
  refine (mem_infinitesimal w t U).2 ((h0.comp hinv).congr fun n => ?_)
  show v x ^ (t n)⁻¹ = w n (T n x) ^ (t n)⁻¹
  rw [hT]

/-- The map from the residue field of `v` to the rescaled ultralimit induced by `toGrowth`, when
`t n` tends to `0` along `U`. -/
noncomputable def residueLift (T : ∀ n, E →+* H n) (hT : ∀ n x, w n (T n x) = v x)
    (ht : Tendsto t U (𝓝 0)) : ResidueField v →+* Lim w t U :=
  Ideal.Quotient.lift _ (mk.comp (toGrowth T hT))
    fun _ hx => Ideal.Quotient.eq_zero_iff_mem.2 (toGrowth_mem_infinitesimal ht hx)

theorem residueLift_residue (ht : Tendsto t U (𝓝 0)) (x : v.valuationSubring) :
    residueLift T hT ht (IsLocalRing.residue _ x) = mk (toGrowth T hT x) :=
  rfl

variable {σ : Type*}

/-- The value at `n` of a polynomial over the valuation ring moved to the growth subring is its
image under `T n`. -/
theorem map_evalAt_map_toGrowth (n : ℕ) (P : MvPolynomial σ v.valuationSubring) :
    MvPolynomial.map (evalAt n) (MvPolynomial.map (toGrowth T hT : _ →+* growth w t U) P) =
      MvPolynomial.map (T n) (MvPolynomial.map (algebraMap v.valuationSubring E) P) := by
  rw [MvPolynomial.map_map, MvPolynomial.map_map]
  exact congrArg (MvPolynomial.map · P) (RingHom.ext fun _ => rfl)

/-- The image in the rescaled ultralimit of a polynomial over the valuation ring moved to the
growth subring is the image of its residue under `residueLift`. -/
theorem map_mk_map_toGrowth (ht : Tendsto t U (𝓝 0)) (P : MvPolynomial σ v.valuationSubring) :
    MvPolynomial.map mk (MvPolynomial.map (toGrowth T hT) P) =
      MvPolynomial.map (residueLift T hT ht)
        (MvPolynomial.map (IsLocalRing.residue v.valuationSubring) P) := by
  rw [MvPolynomial.map_map, MvPolynomial.map_map]
  exact congrArg (MvPolynomial.map · P) (RingHom.ext fun _ => rfl)

end Residue

end Singularity.LargeField.Rescaled
