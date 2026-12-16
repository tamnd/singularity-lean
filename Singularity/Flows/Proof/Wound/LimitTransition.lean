/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.RescaledMatrix
import Singularity.Flows.Proof.Wound.InitialTransition
import Singularity.Flows.Proof.Wound.IntegralNormalBasis

/-!
# The transition between two embeddings of a frame in the rescaled ultralimit

This file is part of step L5 of track T-B of item F33 of the plan for the proof of Statement F
(issue #1434), the descent of a triangular frame from an immediate extension. Let `M M' = 1` be
matrices and `I` a set of polynomials over a field `E` with a valuation `v`, and let `B` be a
normal basis of the polynomials `G` with `linearSubst M G` in the span of `I`, whose members lift
to polynomials `Gt` over the valuation ring. Let `T₁ n, T₂ n : E → H n` be two sequences of maps
that carry `v` to valuations `w n` and agree on the coefficients of `I`, and suppose that the
transitions `τ n = T₁ n (M) T₂ n (M')` are bounded in the sense of `Lim w t U`.

At each `n` the transition carries `T₁ n (G_s)` to the combination of the `T₂ n (G_a)` with its
pivot coefficients (`Singularity.Wound.linearSubst_transition_eq_sum`). These identities lift to
one identity over the growth subring (`Singularity.Wound.linearSubst_growthMatrix_eq_sum`), and the
quotient map onto the rescaled ultralimit turns it into an identity between the residue lifts of
the reductions of `Gt` (`Singularity.Wound.linearSubst_matLim_eq_sum`). So the limit transition
`matLim τ` carries the image of the initial reductions of `M` and `I` under the first residue lift
into the span of their image under the second
(`Singularity.Wound.linearSubst_matLim_mem_spanMap`).

## Main results

* `Singularity.Wound.linearSubst_growthMatrix_eq_sum`: the pivot identity over the growth subring.
* `Singularity.Wound.linearSubst_matLim_eq_sum`: the pivot identity in the rescaled ultralimit,
  for the reductions of the lifts.
* `Singularity.Wound.linearSubst_matLim_mem_spanMap`: the limit transition carries the image of
  the initial reductions under the first residue lift into the span of their image under the
  second.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology MvPolynomial Singularity.LargeField.Rescaled
open scoped NNReal

namespace Singularity

namespace Wound

universe u

/-- A change of coefficients commutes with scalar multiplication. -/
private theorem map_smul_eq {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R)
    (Q : MvPolynomial σ R) : MvPolynomial.map f (c • Q) = f c • MvPolynomial.map f Q := by
  rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]

variable {E : Type*} [Field E] {v : Valuation E ℝ≥0} {m : ℕ}
  {H : ℕ → Type u} [∀ n, Field (H n)] {w : ∀ n, Valuation (H n) ℝ≥0} {t : ℕ → ℝ}
  [Fact (∀ n, 0 < t n)] {U : Ultrafilter ℕ}
  {M M' : Matrix (Fin m) (Fin m) E} {I : Set (MvPolynomial (Fin m) E)}
  {T₁ T₂ : ∀ n, E →+* H n}

/-- **The pivot identity over the growth subring.** The substitution of the transitions
`T₁ n (M) T₂ n (M')`, as a matrix over the growth subring, sends the lift of `G_s` along `T₁` to
the combination of the lifts of the `G_a` along `T₂` with its pivot coefficients. -/
theorem linearSubst_growthMatrix_eq_sum (hM : M * M' = 1)
    (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap))
    (Gt : Fin B.d → MvPolynomial (Fin m) v.valuationSubring)
    (hGt : ∀ a, MvPolynomial.map (algebraMap v.valuationSubring E) (Gt a) = B.G a)
    (hT₁ : ∀ n x, w n (T₁ n x) = v x) (hT₂ : ∀ n x, w n (T₂ n x) = v x)
    (hI : ∀ n, ∀ P ∈ I, ∀ α, T₁ n (P.coeff α) = T₂ n (P.coeff α))
    (hτ : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ),
      w n ((M.map (T₁ n) * M'.map (T₂ n)) a l) ≤ C ^ t n) (s : Fin B.d) :
    linearSubst (growthMatrix (fun n => M.map (T₁ n) * M'.map (T₂ n)) hτ)
        (MvPolynomial.map (toGrowth T₁ hT₁) (Gt s)) =
      ∑ a, (linearSubst (growthMatrix (fun n => M.map (T₁ n) * M'.map (T₂ n)) hτ)
          (MvPolynomial.map (toGrowth T₁ hT₁) (Gt s))).coeff (B.μ a) •
        MvPolynomial.map (toGrowth T₂ hT₂) (Gt a) := by
  have hL : ∀ n, MvPolynomial.map (evalAt n)
      (linearSubst (growthMatrix (fun n => M.map (T₁ n) * M'.map (T₂ n)) hτ)
        (MvPolynomial.map (toGrowth T₁ hT₁) (Gt s))) =
      linearSubst (M.map (T₁ n) * M'.map (T₂ n)) (MvPolynomial.map (T₁ n) (B.G s)) := by
    intro n
    rw [map_linearSubst, map_evalAt_growthMatrix, map_evalAt_map_toGrowth, hGt]
  refine eq_of_map_evalAt fun n => ?_
  rw [hL n, map_sum, linearSubst_transition_eq_sum hM B (T₁ n) (T₂ n) (hI n) (B.mem s)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul_eq, ← coeff_map, hL n, map_evalAt_map_toGrowth, hGt]

/-- **The pivot identity in the rescaled ultralimit.** When `t n` tends to `0` along `U`, the
substitution of the limit transition sends the first residue lift of the reduction of `G_s` to a
combination of the second residue lifts of the reductions of the `G_a`. -/
theorem linearSubst_matLim_eq_sum (ht : Tendsto t U (𝓝 0)) (hM : M * M' = 1)
    (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap))
    (Gt : Fin B.d → MvPolynomial (Fin m) v.valuationSubring)
    (hGt : ∀ a, MvPolynomial.map (algebraMap v.valuationSubring E) (Gt a) = B.G a)
    (hT₁ : ∀ n x, w n (T₁ n x) = v x) (hT₂ : ∀ n x, w n (T₂ n x) = v x)
    (hI : ∀ n, ∀ P ∈ I, ∀ α, T₁ n (P.coeff α) = T₂ n (P.coeff α))
    (hτ : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ),
      w n ((M.map (T₁ n) * M'.map (T₂ n)) a l) ≤ C ^ t n) (s : Fin B.d) :
    linearSubst (matLim (fun n => M.map (T₁ n) * M'.map (T₂ n)) hτ)
        (MvPolynomial.map (residueLift T₁ hT₁ ht) ((B.reduction Gt hGt).G s)) =
      ∑ a, mk ((linearSubst (growthMatrix (fun n => M.map (T₁ n) * M'.map (T₂ n)) hτ)
          (MvPolynomial.map (toGrowth T₁ hT₁) (Gt s))).coeff (B.μ a)) •
        MvPolynomial.map (residueLift T₂ hT₂ ht) ((B.reduction Gt hGt).G a) := by
  have h := congrArg (MvPolynomial.map (mk : growth w t U →+* Lim w t U))
    (linearSubst_growthMatrix_eq_sum hM B Gt hGt hT₁ hT₂ hI hτ s)
  rw [map_linearSubst, ← matLim_eq, map_mk_map_toGrowth ht, map_sum] at h
  rw [NormalBasis.reduction_G, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul_eq, map_mk_map_toGrowth ht, NormalBasis.reduction_G]

/-- **The limit transition carries the initial reductions.** When `t n` tends to `0` along `U`,
the substitution of the limit transition carries the image of every initial reduction of `M` and
`I` under the first residue lift into the span of the image of the initial reductions under the
second residue lift. -/
theorem linearSubst_matLim_mem_spanMap (ht : Tendsto t U (𝓝 0)) (hM : M * M' = 1)
    (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap))
    (Gt : Fin B.d → MvPolynomial (Fin m) v.valuationSubring)
    (hGt : ∀ a, MvPolynomial.map (algebraMap v.valuationSubring E) (Gt a) = B.G a)
    (hT₁ : ∀ n x, w n (T₁ n x) = v x) (hT₂ : ∀ n x, w n (T₂ n x) = v x)
    (hI : ∀ n, ∀ P ∈ I, ∀ α, T₁ n (P.coeff α) = T₂ n (P.coeff α))
    (hτ : ∃ C : ℝ≥0, ∀ a l, ∀ᶠ n in (U : Filter ℕ),
      w n ((M.map (T₁ n) * M'.map (T₂ n)) a l) ≤ C ^ t n)
    {Gb : MvPolynomial (Fin m) (LargeField.ResidueField v)} (hGb : Gb ∈ initialReductions v M I) :
    linearSubst (matLim (fun n => M.map (T₁ n) * M'.map (T₂ n)) hτ)
        (MvPolynomial.map (residueLift T₁ hT₁ ht) Gb) ∈
      spanMap (residueLift T₂ hT₂ ht) (initialReductions v M I : Set _) := by
  classical
  have hexp := (B.reduction Gt hGt).eq_sum_of_eqn (R := LargeField.ResidueField v)
    ((B.reduction Gt hGt).eqn_of_mem hGb)
  simp only [Algebra.algebraMap_self, MvPolynomial.map_id] at hexp
  rw [hexp, map_sum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_smul_eq, map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [linearSubst_matLim_eq_sum ht hM B Gt hGt hT₁ hT₂ hI hτ a]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (B.reduction Gt hGt).mem b, rfl⟩)

end Wound

end Singularity
