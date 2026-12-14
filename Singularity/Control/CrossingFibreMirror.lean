/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingFibreBranch

/-!
# The branches over the endpoint `w_0`

This file completes Example 7.5.6(7) of Volume 10 at the endpoint `w_0`. The fibre over `w_0` is
`{w : |y|_w = e^{-1}, |x|_w = 1}`, and for a closed point `q` of `D_2 \ O = {y = 0, x ≠ 0}`, given
by a monic irreducible `g ∈ k[x]` with `g ≠ x`, its branch is
`B_q = {w : |y|_w = e^{-1}, |g(x)|_w < 1}` (`Singularity.fibreBranchZero`). The book describes the
fibre over `w_0` as the fibre over `w_1` with `x` and `y` exchanged, and the proof does exactly
that. The exchange `x ↔ y` induces a continuous map of the link (`Singularity.swapPoint`) that
sends `w_a` to `w_{1 - a}` and the branch `B_q` over `w_1`, `{w : |x|_w = e^{-1}, |g(y)|_w < 1}`,
into the branch `B_q` over `w_0`. Since `w_1` lies in the closure of the first
(`Singularity.segmentPoint_mem_closure_fibreBranch`), `w_0` lies in the closure of the second.

## Main definitions

* `Singularity.swapPoint`: the point `f ↦ |f(y, x)|_w` of the link, the image of `w` under
  `x ↔ y`.
* `Singularity.fibreBranchZero`: the branch `B_q` of the fibre over `w_0`.

## Main results

* `Singularity.swapPoint_segmentPoint`: the exchange sends `w_a` to `w_{1 - a}`.
* `Singularity.segmentPoint_zero_mem_closure_fibreBranchZero`,
  `Singularity.fibreBranchZero_nonempty`: Example 7.5.6(7) at `w_0`, each branch `B_q` is
  nonempty and `w_0` lies in its closure.
-/

open AlgebraicGeometry MvPolynomial

universe u

namespace Singularity

variable {k : Type u} [Field k]

/-- The exchange `x ↔ y` of the variables of `k[x, y]`. -/
noncomputable abbrev swapVars : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  rename (Equiv.swap (0 : Fin 2) 1)

theorem swapVars_X_zero : swapVars (X 0 : MvPolynomial (Fin 2) k) = X 1 := by
  simp

theorem swapVars_X_one : swapVars (X 1 : MvPolynomial (Fin 2) k) = X 0 := by
  simp

variable (k) in
/-- The image `f ↦ |f(y, x)|_w` of a point `w` of the link of `(𝔸², (xy))` under the exchange
`x ↔ y`. -/
noncomputable def swapPoint
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) :
    LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) :=
  planeSeminormPoint k (comapSeminorm (planeValueSeminorm w) (swapVars (k := k)).toRingHom)
    (fun f => by
      rw [comapSeminorm_apply, planeValueSeminorm_apply]
      exact planeValue_le_one w _)
    (by
      rw [comapSeminorm_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, swapVars_X_zero,
        swapVars_X_one, map_mul, planeValueSeminorm_apply, planeValueSeminorm_apply, mul_comm]
      exact planeValue_X_mul_X w)

theorem planeValue_swapPoint
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (q : MvPolynomial (Fin 2) k) : planeValue (swapPoint k w) q = planeValue w (swapVars q) := by
  rw [swapPoint, planeValue_planeSeminormPoint, comapSeminorm_apply, planeValueSeminorm_apply]
  rfl

variable (k) in
theorem continuous_swapPoint : Continuous (swapPoint k) :=
  continuous_planeSeminormPoint _ _ _ fun q => by
    simp only [comapSeminorm_apply, planeValueSeminorm_apply]
    exact continuous_planeValue _

/-- The value of `w_a` at `f(y, x)` is the value of `w_{1 - a}` at `f`. -/
theorem segmentSeminorm_swapVars (a : ℝ) (q : MvPolynomial (Fin 2) k) :
    segmentSeminorm k a (swapVars q) = segmentSeminorm k (1 - a) q := by
  classical
  rcases q.support.eq_empty_or_nonempty with h | hq
  · rw [MvPolynomial.support_eq_empty.1 h, map_zero, map_zero, map_zero]
  have hs : (swapVars q).support = q.support.image (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)) :=
    support_rename_of_injective (Equiv.injective _)
  have hq' : (swapVars q).support.Nonempty := by
    rw [hs]
    exact hq.image _
  have hw : ∀ t : Fin 2 →₀ ℕ, segmentWeight a (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) t) =
      segmentWeight (1 - a) t := fun t => by
    have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) t 0 = t 1 := by
      conv_lhs => rw [← Equiv.swap_apply_right (0 : Fin 2) 1]
      exact Finsupp.mapDomain_apply_of_injective (Equiv.injective _) t 1
    have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) t 1 = t 0 := by
      conv_lhs => rw [← Equiv.swap_apply_left (0 : Fin 2) 1]
      exact Finsupp.mapDomain_apply_of_injective (Equiv.injective _) t 0
    rw [segmentWeight, segmentWeight, h0, h1]
    ring
  rw [segmentSeminorm_eq_sup' a hq', segmentSeminorm_eq_sup' (1 - a) hq]
  simp only [hs]
  rw [Finset.sup'_image]
  exact Finset.sup'_congr _ rfl fun t _ => by simp only [Function.comp, hw]

/-- The exchange `x ↔ y` sends `w_a` to `w_{1 - a}`. -/
theorem swapPoint_segmentPoint (a : ℝ) :
    swapPoint k (segmentPoint k a) = segmentPoint k (1 - a) := by
  refine eq_of_planeValue_eq fun q => ?_
  rw [planeValue_swapPoint, planeValue_segmentPoint, planeValue_segmentPoint,
    segmentSeminorm_swapVars]
  have hc : segmentClamp (1 - a) = 1 - segmentClamp a := by
    simp only [segmentClamp, max_def, min_def]
    split_ifs <;> linarith
  rw [hc]

/-- The branch `B_q = {w : |y|_w = e^{-1}, |g(x)|_w < 1}` of the fibre over the endpoint `w_0`, at
the closed point `q` of `D_2 \ O = {y = 0, x ≠ 0}` given by `g ∈ k[x]` (Example 7.5.6(7)). -/
def fibreBranchZero (g : Polynomial k) :
    Set (LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) :=
  {w | planeValue w (X 1) = Real.exp (-1) ∧ planeValue w (Polynomial.aeval (X 0) g) < 1}

/-- The form `G_g` of `Singularity.fibreForm` for `a = 1`, `(i, j) = (1, 0)`, is `g(y)`. -/
theorem fibreForm_one_zero (g : Polynomial k) {N : ℕ} (hN : g.natDegree ≤ N) :
    fibreForm k 1 0 g N = Polynomial.aeval (X 1) g := by
  have e : (MvPolynomial.aeval ![(X 1 : MvPolynomial (Fin 2) k) ^ 1, X 0 ^ 0]) =
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k)).comp
        (MvPolynomial.aeval ![(Polynomial.X : Polynomial k), 1]) := by
    refine MvPolynomial.algHom_ext fun t => ?_
    fin_cases t <;> simp
  rw [fibreForm, e, AlgHom.comp_apply, Polynomial.aeval_homogenize_X_one g hN]

/-- The exchange `x ↔ y` sends the branch `B_q` over `w_1` into the branch `B_q` over `w_0`. -/
theorem swapPoint_mem_fibreBranchZero {g : Polynomial k}
    {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)}
    (hw : w ∈ fibreBranch 1 0 g) : swapPoint k w ∈ fibreBranchZero g := by
  obtain ⟨h0, h1⟩ := hw
  rw [fibreForm_one_zero g le_rfl, fibreScale] at h1
  rw [fibreParam] at h0
  refine ⟨?_, ?_⟩
  · rw [planeValue_swapPoint, swapVars_X_one, h0]
    norm_num
  · rw [planeValue_swapPoint, ← Polynomial.aeval_algHom_apply, swapVars_X_zero]
    simpa using h1

/-- **Example 7.5.6(7)** of Volume 10, at the endpoint `w_0`: the point `w_0` lies in the closure
of the branch `B_q` at every closed point `q` of `D_2 \ O`, given by a monic irreducible
`g ∈ k[x]` with `g ≠ x`. This is the case `w_1` (`Singularity.segmentPoint_mem_closure_fibreBranch`
with `(i, j) = (1, 0)`) with `x` and `y` exchanged. -/
theorem segmentPoint_zero_mem_closure_fibreBranchZero {g : Polynomial k} (hgm : g.Monic)
    (hgi : Irreducible g) (hgX : g ≠ Polynomial.X) :
    segmentPoint k 0 ∈ closure (fibreBranchZero g) := by
  have h := segmentPoint_mem_closure_fibreBranch one_pos ((Nat.coprime_zero_right 1).2 rfl)
    hgm hgi hgX
  have e : fibreParam 1 0 = 1 := by norm_num [fibreParam]
  rw [e] at h
  have := map_mem_closure (continuous_swapPoint k) h fun w hw => swapPoint_mem_fibreBranchZero hw
  rwa [swapPoint_segmentPoint, sub_self] at this

/-- **Example 7.5.6(7)** of Volume 10, at the endpoint `w_0`: the branch `B_q` at every closed
point `q` of `D_2 \ O` is nonempty. -/
theorem fibreBranchZero_nonempty {g : Polynomial k} (hgm : g.Monic) (hgi : Irreducible g)
    (hgX : g ≠ Polynomial.X) : (fibreBranchZero g).Nonempty :=
  closure_nonempty_iff.1 ⟨_, segmentPoint_zero_mem_closure_fibreBranchZero hgm hgi hgX⟩

end Singularity
