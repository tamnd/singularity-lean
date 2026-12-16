/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushJacobian
import Singularity.Charts.Tower.OverChartBase

/-!
# The image of a push is full

Row 4 of route R1 for Statement C pushes a full field `K` along a parameter `u` by a
`k`-embedding `Q : K(u) → Ω`. This file shows that the image `Q(K(u))` is full, given the
Jacobian bound for the push (`Charts.PushedJacobianBound`) and a regular local chart `Cu` of the
image that is dominated by the monomial chart `R₁` of the bound.

## Main results

* `Charts.IsLogJacobianMatrix.absVal_det_eq`: the absolute value of a logarithmic Jacobian does
  not depend on the bijection of the coordinates.
* `Charts.isFull_of_dominates`: if a monomial chart `C` of `L` dominates a regular local chart
  `Cu` and `ε > 0` bounds `|logJac(Cu, C′)|` from below for every monomial chart `C′` of `L`
  that dominates `C`, then `L` is full.
* `Charts.isFull_fieldRange_of_pushedJacobianBound`: the image `Q(K(u))` of a push is full.

## The proof

Two logarithmic Jacobian matrices of `C` with respect to a regular local chart `C′` are both
the matrix of the log-dual derivations of `C′`, so one is the other with its columns permuted,
and their determinants agree up to sign. Logarithmic Jacobian matrices compose, so
`|logJac(Cu, C′)| = |logJac(Cu, C)| |logJac(C, C′)| ≤ |logJac(C, C′)|`, as `C` dominates `Cu`.
For the push, every monomial chart `R″` of the image that dominates `R₁` again satisfies the
hypotheses of the Jacobian bound, since rings, monomials and monomial denominators pass along
domination, so `ε = logJacInf K C₁` works; it is positive since `K` is full.

This file is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **The logarithmic Jacobian does not depend on the bijection.** Two logarithmic Jacobian
matrices of `C` with respect to a regular local chart `C′`, for two bijections of the coordinates,
have determinants of the same absolute value. -/
theorem IsLogJacobianMatrix.absVal_det_eq {C C' : Chart k κ} (hC' : IsRegularLocalChart L C')
    {e e' : C.Idx ≃ C'.Idx} {M M' : Matrix C.Idx C.Idx L} (h : IsLogJacobianMatrix L C C' e M)
    (h' : IsLogJacobianMatrix L C C' e' M') :
    absVal ((M'.det : L) : HahnSeries ℝ κ) = absVal ((M.det : L) : HahnSeries ℝ κ) := by
  classical
  have hM : M' = M.submatrix id (e'.trans e.symm) := by
    rw [h.eq_logDual hC', h'.eq_logDual hC']
    ext l m
    simp
  rw [hM, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.trans e.symm)) with hs | hs <;> simp [hs]

/-- **Fullness through a dominated regular local chart.** Let the monomial chart `C` of `L`
dominate the regular local chart `Cu`, and let `ε > 0` satisfy `ε ≤ |logJac(Cu, C′)|`, for some
bijection of the coordinates, for every monomial chart `C′` of `L` that dominates `C`. Then `L` is
full, with the chart `C` and the bound `ε`. -/
theorem isFull_of_dominates {Cu C : Chart k κ} (hCu : IsRegularLocalChart L Cu)
    (hC : IsMonomialChart L C) (hd : C.Dominates Cu) {ε : ℝ≥0} (hε : 0 < ε)
    (h : ∀ C' : Chart k κ, IsMonomialChart L C' → C'.Dominates C →
      ∃ (e : Cu.Idx ≃ C'.Idx) (M : Matrix Cu.Idx Cu.Idx L), IsLogJacobianMatrix L Cu C' e M ∧
        ε ≤ absVal ((M.det : L) : HahnSeries ℝ κ)) :
    IsFull L := by
  obtain ⟨e₁⟩ := hCu.nonempty_idx_equiv hC.toIsRegularLocalChart
  have hM₁ := isLogJacobianMatrix_logDual (C := Cu) hC.toIsRegularLocalChart e₁
  refine ⟨C, hC, ε, hε, fun C' hC' hd' e M hM => ?_⟩
  obtain ⟨e₂, M₂, hM₂, hε₂⟩ := h C' hC' hd'
  refine hε₂.trans ?_
  rw [(hM₁.trans hM).absVal_det_eq hC'.toIsRegularLocalChart hM₂,
    Bridge.absVal_det_mul_submatrix]
  exact mul_le_of_le_one_left zero_le
    (Chart.Dominates.absVal_det_le_one hCu hC.toIsRegularLocalChart hd hM₁)

/-- **The image of a push is full.** Let `K` be a full field with local monomialization and
`Q : K(u) → Ω` a push that satisfies the Jacobian bound `Charts.PushedJacobianBound` and its
hypotheses, for a monomial chart `R₁` of the image `Q(K(u))` and the pushed chart `Cu` of `C₁`.
If `Cu` is a regular local chart of the image and `R₁` dominates `Cu`, then the image is full. -/
theorem isFull_fieldRange_of_pushedJacobianBound {K F : IntermediateField k (HahnSeries ℝ κ)}
    {C₁ C₃ : Chart k κ} {u : HahnSeries ℝ κ} (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ)
    (hJ : PushedJacobianBound K F C₁ C₃ u Q) (hLM : HasLM K) (hfull : IsFull K)
    (hC₁ : IsMonomialChart K C₁) (h13 : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (h13m : ∀ f, IsMonomial C₁ f → IsMonomial C₃ f) (hQu : Q (adjoinParam K u) = u)
    (hiso : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
      absVal (Q f) = absVal (f : HahnSeries ℝ κ))
    (hser : ∃ (e : ℕ) (σ : Fin e → HahnSeries ℝ κ) (r t θ : ℝ≥0) (P₀ : K →ₐ[k] HahnSeries ℝ κ),
      IsPushSeries K F C₃ u Q σ r t θ P₀)
    {R₁ : Chart k κ} (hR₁ : IsMonomialChart Q.fieldRange R₁)
    (hR₁3 : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      Q f ∈ R₁.ring ∧ (IsMonomial C₃ f → IsMonomial R₁ (Q f)))
    (hR₁u : IsMonomial R₁ u)
    (hR₁d : HasMonomialDenominators R₁
      (Q '' {f | (f : HahnSeries ℝ κ) ∈ C₁.model ⊔ Algebra.adjoin k {u}}))
    (Cu : Chart k κ) (eP : Option C₁.Idx ≃ Cu.Idx)
    (hcoord : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.coord l →
      Cu.coord (eP (some l)) = Q f)
    (hnorm : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.normalizer l →
      Cu.normalizer (eP (some l)) = Q f)
    (hcu : Cu.coord (eP none) = u) (hnu : Cu.normalizer (eP none) = u)
    (hCu : IsRegularLocalChart Q.fieldRange Cu) (hdu : R₁.Dominates Cu) :
    IsFull Q.fieldRange := by
  set A : Subring (HahnSeries ℝ κ) :=
    (((C₁.model ⊔ Algebra.adjoin k {u}).comap (adjoinTuple K ![u]).val).map Q).toSubring
  have hA : (A : Set (HahnSeries ℝ κ)) =
      Q '' {f | (f : HahnSeries ℝ κ) ∈ C₁.model ⊔ Algebra.adjoin k {u}} := by
    rw [Subalgebra.coe_toSubring, Subalgebra.coe_map, Subalgebra.coe_comap]
    rfl
  rw [← hA] at hR₁d
  have hR₁r := hR₁.toIsRegularLocalChart
  refine isFull_of_dominates hCu hR₁ hdu (Bridge.logJacInf_pos hLM hfull hC₁) fun R hR hdR => ?_
  have hRr := hR.toIsRegularLocalChart
  obtain ⟨e, M, hM, hle, -, -⟩ := hJ hLM hC₁ h13 h13m hQu hiso hser R hR
    (fun f hf => ⟨hdR.ring_le (hR₁3 f hf).1, fun hm => hdR.isMonomial hR₁r hRr ((hR₁3 f hf).2 hm)⟩)
    (hdR.isMonomial hR₁r hRr hR₁u) (hA ▸ hdR.hasMonomialDenominators hR₁r hRr hR₁d) Cu eP hcoord
    hnorm hcu hnu
  exact ⟨e, M, hM, hle⟩

end Singularity.Charts
