/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LMField
import Singularity.Charts.Proof.PushCoord
import Singularity.Charts.Proof.PushFull
import Singularity.Charts.Proof.PushJacobianProof
import Singularity.Charts.Proof.PushRefChart
import Singularity.Charts.Proof.ThetaPushLater
import Singularity.Charts.Proof.TinyRadius

/-!
# The later field of a theta push is full

A push of route Θ sends the field `K` of a flat datum to `Q(K)` and adjoins the parameter `u`;
the later field is `Q(K)(u)`. This file shows that the later field is full, which is the
fullness hypothesis of `Charts.ThetaPush.isFlatDatum_later`.

## Main results

* `Charts.Datum.IsFlatDatum.hasLM_field`: the field of a datum of C♭ has local
  monomialization when the allowed automorphisms are isometric.
* `Charts.ThetaPush.fieldRange_eq_later_field`: an extension `Q′` of `Q` to `K(u)` that fixes
  `u` has field range the later field.
* `Charts.isFull_fieldRange_of_push`: the image `Q(K(u))` of a push is full, given the Jacobian
  bound for the push.
* `Charts.ThetaPush.isFull_later`: the later field of a theta push is full.

## The proof

The pushed chart `Cu` of a monomial chart `C₁` of `K` is a regular local chart of `Q(K(u))`
(`Charts.isRegularLocalChart_pushChart`), and `Charts.exists_pushRefChart` gives a monomial chart
`R₁` of `Q(K(u))` that dominates `Cu` and satisfies the hypotheses of the Jacobian bound at `R₁`.
The bound then makes `Q(K(u))` full (`Charts.isFull_fieldRange_of_pushedJacobianBound`). If
`0 < logJacInf K C₁`, then `K` is full, since the chart constant is `0` off full fields. For a
theta push, `Q′(K(u)) = Q(K)(u)` is the later field, and `K` is full with local
monomialization since `D` is a flat datum.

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

/-- The field `K = K₀(T)` of a datum of C♭ has local monomialization, when the allowed
automorphisms are isometric: the datum without translations is a datum of Statement C with the
same field. -/
theorem Datum.IsFlatDatum.hasLM_field {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ g, G g → IsIsometric g) {n : ℕ} {D : Datum k κ} (hD : D.IsFlatDatum G n) :
    HasLM D.field :=
  ((hD.dropTranslations (Ψ' := ∅) (by simp)).isDatum_of_m_eq_zero rfl).hasLM_field hG

/-- **The image of a push is full.** Let `K` have local monomialization, `C₁` a monomial chart
of `K` with `0 < logJacInf K C₁`, whose ring lies in that of the regular local chart `C₃`, with
monomials of `C₁` monomials of `C₃`. Let `Q : K(u) → Ω` fix `u`, keep `|·|` on the monomials of
`C₃`, have the series shape of `Charts.IsPushSeries` on the ring of `C₃`, and map the ring of
`C₃` into the closed unit ball and its maximal ideal into the open one. If `|u| < 1`, the image
`Q(K(u))` has local monomialization and `Q` satisfies the Jacobian bound, then `Q(K(u))` is
full. -/
theorem isFull_fieldRange_of_push (K F : IntermediateField k (HahnSeries ℝ κ))
    (C₁ C₃ : Chart k κ) (u : HahnSeries ℝ κ) (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) :
    HasLM K → IsMonomialChart K C₁ → IsRegularLocalChart K C₃ → 0 < Bridge.logJacInf K C₁ →
    (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring → (∀ f, IsMonomial C₁ f → IsMonomial C₃ f) →
    Q (adjoinParam K u) = u →
    (∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
      absVal (Q f) = absVal (f : HahnSeries ℝ κ)) →
    (∃ (e : ℕ) (σ : Fin e → HahnSeries ℝ κ) (r t θ₀ : ℝ≥0) (P₀ : K →ₐ[k] HahnSeries ℝ κ),
      IsPushSeries K F C₃ u Q σ r t θ₀ P₀) →
    (∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      absVal (Q f) ≤ 1 ∧ (absVal (f : HahnSeries ℝ κ) < 1 → absVal (Q f) < 1)) →
    absVal u < 1 → HasLM Q.fieldRange →
    PushedJacobianBound K F C₁ C₃ u Q → IsFull Q.fieldRange := by
  intro hLM hC₁ hC₃ hpos h13 h13m hQu hiso hser hcen hu1 hLMQ hJ
  have hfull : IsFull K := by
    by_contra h
    exact hpos.ne' (logJacInf_eq_zero_of_not_isFull hC₁ h)
  have hu : Transcendental K u := by
    obtain ⟨_, _, _, _, _, _, hPS⟩ := hser
    exact hPS.transcendental
  have hC₁R := hC₁.toIsRegularLocalChart
  obtain ⟨R₁, hR₁, hR₁3, hR₁u, hR₁d, hdu⟩ := exists_pushRefChart hC₁ hC₃ h13 h13m hQu hiso hcen
    (fun h => hu (h ▸ isAlgebraic_zero)) hu1 hLMQ
  exact isFull_fieldRange_of_pushedJacobianBound Q hJ hLM hfull hC₁ h13 h13m hQu hiso hser hR₁
    hR₁3 hR₁u hR₁d _ (pushChartIdx Q hC₁R) (pushChart_coord_pushChartIdx_some Q hC₁R)
    (pushChart_normalizer_pushChartIdx_some Q hC₁R) (pushChart_coord_pushChartIdx_none Q hC₁R)
    (pushChart_normalizer_pushChartIdx_none Q hC₁R)
    (isRegularLocalChart_pushChart hC₁R (absVal_push_of_mem_ring hC₁R h13 h13m hiso hcen) hQu hu
      hu1) hdu

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

/-- An extension `Q′` of `Q` to `K(u)` that fixes `u` has field range `Q(K)(u)`, the later
field. -/
theorem fieldRange_eq_later_field (hP : P.IsPushCore)
    (Q' : adjoinTuple D.field ![P.u] →ₐ[k] HahnSeries ℝ κ)
    (hQ'f : ∀ f : D.field, Q' (toAdjoinParam D.field P.u f) = P.Qf f)
    (hQ'u : Q' (adjoinParam D.field P.u) = P.u) :
    Q'.fieldRange = P.later.field := by
  have h : pushField Q' = IntermediateField.adjoin k (P.Qf '' D.field) := by
    rw [← P.pushOn_fieldRange hP (le_adjoinTuple D.field D.a), pushField]
    refine congrArg AlgHom.fieldRange (AlgHom.ext fun f => ?_)
    rw [AlgHom.comp_apply, P.pushOn_apply hP]
    exact (congrArg Q' (Subtype.ext rfl)).trans (hQ'f f)
  rw [fieldRange_eq_adjoinOne hQ'u, h, P.later_field, adjoinTuple_eq_adjoinOne]

/-- **The later field of a push is full.** Let `D` be a flat datum for a class `G` of isometric
automorphisms, `P` a push with core `hP`, and `Q′` an extension of `Q` to `K(u)` that fixes `u`.
Let `C₁` be a monomial chart of `K` whose ring lies in that of the regular local chart `C₃`, with
monomials of `C₁` monomials of `C₃`, and let `Q′` keep `|·|` on the monomials of `C₃`, map the
ring of `C₃` into the closed unit ball and its maximal ideal into the open one, have the series
shape of `Charts.IsPushSeries` and satisfy the Jacobian bound. If the later field has local
monomialization, then it is full. -/
theorem isFull_later (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ g, G g → IsIsometric g) {n : ℕ} (hD : D.IsFlatDatum G n)
    (hLM' : HasLM P.later.field) {C₁ C₃ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁)
    (hC₃ : IsRegularLocalChart D.field C₃) (h13 : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (h13m : ∀ f, IsMonomial C₁ f → IsMonomial C₃ f)
    (Q' : adjoinTuple D.field ![P.u] →ₐ[k] HahnSeries ℝ κ)
    (hQ'f : ∀ f : D.field, Q' (toAdjoinParam D.field P.u f) = P.Qf f)
    (hQ'u : Q' (adjoinParam D.field P.u) = P.u)
    (hiso : ∀ f : adjoinTuple D.field ![P.u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      IsMonomial C₃ f → absVal (Q' f) = absVal (f : HahnSeries ℝ κ))
    (hcen : ∀ f : adjoinTuple D.field ![P.u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      absVal (Q' f) ≤ 1 ∧ (absVal (f : HahnSeries ℝ κ) < 1 → absVal (Q' f) < 1))
    {F : IntermediateField k (HahnSeries ℝ κ)}
    (hser : ∃ (e : ℕ) (σ : Fin e → HahnSeries ℝ κ) (r t θ₀ : ℝ≥0)
      (P₀ : D.field →ₐ[k] HahnSeries ℝ κ), IsPushSeries D.field F C₃ P.u Q' σ r t θ₀ P₀)
    (hJ : PushedJacobianBound D.field F C₁ C₃ P.u Q') :
    IsFull P.later.field := by
  have hLM := hD.hasLM_field hG
  have hu : absVal P.u = P.r := by simpa using hP.gauss_u.absVal_eq 0
  rw [← P.fieldRange_eq_later_field hP Q' hQ'f hQ'u] at hLM' ⊢
  exact isFull_fieldRange_of_push D.field F C₁ C₃ P.u Q' hLM hC₁ hC₃
    (Bridge.logJacInf_pos hLM hD.full hC₁) h13 h13m hQ'u hiso hser hcen (hu ▸ hP.r_lt_one) hLM' hJ

end ThetaPush

end Singularity.Charts
