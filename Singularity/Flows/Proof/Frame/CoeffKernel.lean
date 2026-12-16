/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FreeModule.Basic
import Singularity.Flows.Proof.Frame.Wound

/-!
# Kernels of coefficient matrices extend by scalars

This file is part 3a of step C3a of item F41 of the plan for Statement F (issue #1434), step 3 of
Lemma RS. Let `c` be a matrix over a field `κ` with rows indexed by a finite set `B` of exponents.
Its kernel, as polynomials, is the set of polynomials `G` over `κ` with support in `B` and
`∑_{β ∈ B} G_β c_βs = 0` for every column `s`. For a ring map `φ : κ → R`, a polynomial over `R`
with support in `B` killed by the image of `c` lies in the `R`-span of the image of this kernel.

## Main definitions

* `Singularity.Wound.coeffKernel`: the polynomials with support in `B` killed by `c`.

## Main results

* `Singularity.Wound.mem_spanMap_coeffKernel`: kernels extend by scalars.

## Proof

Let `R` be a `κ`-module through `φ` and write each coefficient of `Q` in a `κ`-basis `b` of `R`. The
`i`-th coordinates form a polynomial `Q_i` over `κ`, and applying the coordinate map to the relation
`∑_β c_βs Q_β = 0` puts `Q_i` in the kernel. Then `Q = ∑_i b_i φ(Q_i)`, coefficient by coefficient.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

noncomputable section

namespace Singularity

namespace Wound

section Kernel

variable {κ R : Type*} [Field κ] [CommRing R] {m r : ℕ}

/-- The polynomials with support in `B` killed by the matrix `c`: `∑_{β ∈ B} G_β c_βs = 0` for
every column `s`. -/
def coeffKernel (B : Finset (Fin m →₀ ℕ)) (c : (Fin m →₀ ℕ) → Fin r → κ) :
    Set (MvPolynomial (Fin m) κ) :=
  {G | G.support ⊆ B ∧ ∀ s, ∑ β ∈ B, G.coeff β * c β s = 0}

/-- **Kernels extend by scalars.** A polynomial `Q` over `R` with support in `B` and
`∑_{β ∈ B} Q_β φ(c_βs) = 0` for every `s` lies in the `R`-span of the image under `φ` of the
`κ`-kernel of `c`. -/
theorem mem_spanMap_coeffKernel (φ : κ →+* R) {B : Finset (Fin m →₀ ℕ)}
    (c : (Fin m →₀ ℕ) → Fin r → κ) {Q : MvPolynomial (Fin m) R} (hQ : Q.support ⊆ B)
    (h : ∀ s, ∑ β ∈ B, Q.coeff β * φ (c β s) = 0) : Q ∈ spanMap φ (coeffKernel B c) := by
  classical
  let _ : Algebra κ R := φ.toAlgebra
  let b := Module.Free.chooseBasis κ R
  let Qi : Module.Free.ChooseBasisIndex κ R → MvPolynomial (Fin m) κ := fun i =>
    ∑ β ∈ B, MvPolynomial.monomial β (b.repr (Q.coeff β) i)
  have hcoeff : ∀ i β, (Qi i).coeff β = if β ∈ B then b.repr (Q.coeff β) i else 0 := by
    intro i β
    simp only [Qi, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hker : ∀ i, Qi i ∈ coeffKernel B c := by
    refine fun i => ⟨fun β hβ => ?_, fun s => ?_⟩
    · by_contra hB
      exact (MvPolynomial.mem_support_iff.1 hβ) (by rw [hcoeff, ite_eq_right hB])
    · have e := congrArg (fun x => b.repr x i) (h s)
      simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_zero, Pi.zero_apply] at e
      rw [← e]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [hcoeff, ite_eq_left hβ, mul_comm (Q.coeff β),
        show φ (c β s) * Q.coeff β = c β s • Q.coeff β from (Algebra.smul_def _ _).symm,
        map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hQ' : Q = ∑ i ∈ B.biUnion fun β => (b.repr (Q.coeff β)).support,
      b i • MvPolynomial.map φ (Qi i) := by
    ext β
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, hcoeff,
      smul_eq_mul]
    by_cases hβ : β ∈ B
    · simp only [ite_eq_left hβ]
      conv_lhs => rw [← b.linearCombination_repr (Q.coeff β)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (Q.coeff β))
        (Finset.subset_biUnion_of_mem (fun β => (b.repr (Q.coeff β)).support) hβ)
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    · simp only [ite_eq_right hβ, map_zero, mul_zero, Finset.sum_const_zero]
      exact MvPolynomial.notMem_support_iff.1 fun h => hβ (hQ h)
  rw [hQ']
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Qi i, hker i, rfl⟩)

end Kernel

end Wound

end Singularity
