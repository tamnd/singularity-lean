/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushCoord
import Singularity.Charts.Proof.PushDer
import Singularity.Charts.Proof.PushJacMonomial
import Singularity.Charts.Proof.PushJacobianProof

/-!
# The Jacobian bound for a pushed embedding

This file proves `Charts.PushedJacobianBound` when the coefficient field of the push series is
`F = K(w)` for a Gauss tuple `w` over `K` with positive radii.

* `Charts.pushedJacobianBound_of_isGaussTuple`: the bound.

## The proof

The pushed coordinates `(Q z, u)` are algebraically independent, and `Q(K(u))` is separable over
the field they generate, so they form a transcendence basis of `Q(K(u))`. The coordinates of the
monomial chart `R₁` form another one. So the two index types are in bijection, and the
log-dual derivations of `R₁` give the log Jacobian matrix `M` of the pushed chart `Cu` against
`R₁`. The derivations near the push (`Charts.exists_pushDer`) give
`logJacInf K C₁ ≤ |det M|` (`Charts.logJacInf_le_absVal_det_push`), and `det M` lies in the ring
of `R₁` and is a monomial of `R₁` (`Charts.IsLogJacobianMatrix.det_mem_and_isMonomial_push`).

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The Jacobian bound for a pushed embedding, with Gauss coefficients.** If `w` is a Gauss tuple
over `K` with positive radii, then `Charts.PushedJacobianBound` holds with the coefficient field
`F = K(w)`. -/
theorem pushedJacobianBound_of_isGaussTuple {K : IntermediateField k (HahnSeries ℝ κ)}
    {C₁ C₃ : Chart k κ} {u : HahnSeries ℝ κ} {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ}
    {N : ℕ} {w : Fin N → HahnSeries ℝ κ} {ρ : Fin N → ℝ≥0} (hw : IsGaussTuple K w ρ)
    (hρ : ∀ i, 0 < ρ i) : PushedJacobianBound K (adjoinTuple K w) C₁ C₃ u Q := by
  intro hLM hC₁ hC₁₃ hmono hQu hQabs ⟨n, σ, r, t, θ, P₀, hPS⟩ R₁ hR₁ hQR huR hT Cu eP hcoord
    hnorm hcu hnu
  have hC₁R := hC₁.toIsRegularLocalChart
  have hu : Transcendental K u := hPS.transcendental
  -- the pushed coordinates and the coordinates of `R₁` are transcendence bases of `Q(K(u))`
  have hsep := isSeparable_pushCoord (Q := Q) (hC := hC₁R)
  have hb₁ : IsTranscendenceBasis k (pushCoord Q hC₁R) :=
    (algebraicIndependent_pushCoord hu).isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  have hb₂ := isTranscendenceBasis_coord hR₁.toIsRegularLocalChart
  obtain ⟨eR⟩ := Cardinal.lift_mk_eq'.1 (hb₁.lift_cardinalMk_eq hb₂)
  have hM := isLogJacobianMatrix_logDual hR₁.toIsRegularLocalChart (eP.symm.trans eR)
  exact ⟨_, _, hM,
    logJacInf_le_absVal_det_push Q hLM hC₁ hR₁ Cu eP hnorm hcu hnu hu.ne_zero hQu hPS.θ_lt
      (exists_pushDer hLM hC₁ hC₁₃ hmono hQu hQabs hw hρ hPS R₁ Cu eP hcoord hnorm) _ hM,
    IsLogJacobianMatrix.det_mem_and_isMonomial_push hC₁R hu hQu hC₁₃ hmono hR₁ hQR huR hT Cu eP
      hcoord hnorm hcu hnu hM⟩

end Singularity.Charts
