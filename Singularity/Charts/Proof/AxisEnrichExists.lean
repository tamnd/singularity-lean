/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisEnrichConfig
import Singularity.Charts.Proof.BoundaryModel
import Singularity.Charts.Proof.TightFlatFlows
import Singularity.Charts.Proof.TightFlatPin

/-!
# Enrichments exist

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). Let `X` be a configuration whose
formal flows have polynomial models. This file builds an enrichment of `X` by axis variables
(`Charts.Enrichment`), and shows that a Hensel push of the enriched configuration `X⁺` is a Hensel
push of `X`.

## The proof

* The new variables `b` form a Gauss tuple over `K(a)` whose radii are the radii of the formal
  flows. It exists in the model, since `K(a)` has countable transcendence degree over `k`
  (`Charts.exists_isGaussTuple`). Over the smaller field `K` it is still a Gauss tuple.
* The old block extends each flow `g_t` of `X` to `K(b)` so as to fix `b`
  (`Charts.IsGenericFlow.exists_extend_fixing_model`). The group law of `g_t` passes to `K(b)`
  because `b` is a Gauss tuple over `K` (`Charts.HasGroupLaw.adjoinTuple_of_eqOn`).
* The flow of `l` in the torus block is a torus flow for `b_l` over `K` that moves `b_l` by
  `1 + a_0` (`Charts.exists_isTorusFlow_model`).
* The flow of `l` in the axis block is the flow at the boundary of a polynomial model `k(t, θ)` of
  `α_l`, taken at the radius of `α_l` and the monomial `b_l a_0`
  (`Charts.FormalFlow.IsPolynomialModel.exists_axisFlow`). Since `(b, a)` is a Gauss tuple over
  `K`, it applies. On the local ring of `k[t, θ]` the coefficients of `α_l` have size at most `1`,
  so the flow is an axis family there, and `k[t, θ]` is an affine model of `K`.
* A Hensel push of `X⁺` has new variables `u`, Gauss over `K(b)`. Then `(b, u)` is Gauss over `K`
  (`Charts.IsGaussTuple.finAppend`), and `K(b)(u) = K(b, u)`, so the same embedding of `K₀` gives
  a Hensel push of `X`.

## Main results

* `Charts.Enrichment.exists_enrichment`: a configuration with polynomial models has an enrichment.
* `Charts.Enrichment.isAlgPushOf`: a Hensel push of `X⁺` is a Hensel push of `X`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Enrichment

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {X : Configuration k κ} {n : ℕ}

/-- **Enrichments exist.** Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed
with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let the class `G` hold the
identity, consist of isometric automorphisms and be closed under composition on the right with
isometric automorphisms that fix `k`. Then every configuration `X` whose formal flows have
polynomial models has an enrichment for `G`. -/
theorem exists_enrichment {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hX : X.IsConfiguration G n) (hpoly : X.HasPolynomialModels) :
    Nonempty (Enrichment G X) := by
  classical
  have hK : Algebra.trdeg k X.field ≤ ℵ₀ := (Monomialization.trdeg_lt_aleph0_of_fg hX.fg_field).le
  have hρ : ∀ l, 0 < (X.α l).radius := hX.radius_pos
  have hN : 0 < X.N := hX.N_pos
  -- the new variables `b`
  obtain ⟨b, hb⟩ : ∃ b : Fin X.m → Ω,
      IsGaussTuple (adjoinTuple X.field X.a) b fun l => (X.α l).radius :=
    let ⟨_, h⟩ := exists_isGaussTuple h0 h1 (trdeg_adjoinTuple_le_aleph0 hK X.a)
      (fun l => (X.α l).radius) hρ
    ⟨_, h⟩
  have hbK : IsGaussTuple X.field b fun l => (X.α l).radius := hb.mono (le_adjoinTuple _ _)
  have hE : ∀ f ∈ X.field, f ∈ henselization (adjoinTuple X.field X.a) := fun f hf => by
    rw [← coe_henselizationField]
    exact le_henselizationField _ (le_adjoinTuple _ _ hf)
  -- the old block
  choose gOld hOflow hOeq hOfix using fun t =>
    (hX.flow t).exists_extend_fixing_model (p := p) h0 h1 hK hGiso hG hX.gauss hρ hb
  -- the torus block
  choose gTor hTflow hTtor _ using fun l =>
    exists_isTorusFlow_model (p := p) h0 h1 hK hGiso hG hG1 hX.gauss hρ hb l ⟨0, hN⟩
  -- the axis block, with the models `k[t, θ]` of the formal flows
  have hw : IsGaussTuple X.field (Sum.elim b X.a) (Sum.elim (fun l => (X.α l).radius) 1) :=
    (hX.gauss.sumElim hb).sumElim_swap
  have hax : ∀ l, ∃ (Φ : Ω ≃+* Ω) (A : Subalgebra k Ω),
      IsGenericFlow G (adjoinTuple X.field b) X.a Φ ∧
      HasGroupLaw (adjoinTuple X.field b) X.a Φ ∧
      IsAxisFamily X.field (X.α l).toAlgHom (localRing A) (b l) X.a ⟨0, hN⟩ Φ ∧
      (∀ l', Φ (b l') = b l') ∧ IsAffineModelIn X.field A := fun l => by
    obtain ⟨D, t, θ, P, hP⟩ := (X.α l).hasPolynomialModel_iff.1 (hpoly l)
    obtain ⟨Φ, -, -, hflow, hlaw, hfam, -, hfix⟩ := hP.exists_axisFlow (p := p) h0 h1 hK hG hG1
      hw hρ l ⟨0, hN⟩ (X.α l).radius_le_cap (X.α l).isNormNonincreasingAt_radius
    have hA := hP.isAffineModelIn
    exact ⟨Φ, _, hflow, hlaw,
      hfam _ hA.localRing_subset fun f hf e => hP.absVal_coeff_le_one hf e, hfix, hA⟩
  choose gAx A hAflow hAlaw hAfam hAfix hAmodel using hax
  exact ⟨{
    b := b
    gauss := hb
    gaussK := hbK
    gOld := gOld
    gAx := gAx
    gTor := gTor
    R := fun l => localRing (A l)
    A := A
    old_flow := hOflow
    old_law := fun t => (hX.groupLaw t).adjoinTuple_of_eqOn hbK (hGiso _ (hOflow t).1)
      (fun f hf => hOeq t f (hE f hf)) (hOfix t)
    old_eq := hOeq
    old_fix := hOfix
    ax_flow := hAflow
    ax_law := hAlaw
    ax_axis := fun l _ => hAfam l
    ax_fix := hAfix
    model := hAmodel
    model_le := fun _ _ hf => Monomialization.mem_localRing_of_mem hf
    R_le := fun l => (hAmodel l).localRing_subset
    tor_flow := hTflow
    tor_law := fun l => (hTtor l).hasGroupLaw
    tor_torus := hTtor }⟩

/-- **Hensel pushes of the enriched configuration.** A Hensel push `X'` of the enriched
configuration `X⁺` is a Hensel push of `X`: its new variables `u` follow `b`, so that `(b, u)` is
a Gauss tuple over `K` with positive radii, and `K(b)(u) = K(b, u)`. -/
theorem isAlgPushOf (E : Enrichment G X) (hX : X.IsConfiguration G n)
    (hind : AlgebraicIndependent X.field E.b) {X' : Configuration k κ}
    (h : (E.toConfiguration hind).IsAlgPushOf X') : X.IsAlgPushOf X' := by
  obtain ⟨d, u, c, Q, hu, hc, hQ, hK⟩ := h
  rw [E.field_toConfiguration hind] at hu hQ
  rw [adjoinTuple_adjoinTuple_append X.field E.b u] at hQ
  refine ⟨X.m + d, Fin.append E.b u, Fin.append (fun l => (X.α l).radius) c, Q,
    E.gaussK.finAppend hu, fun i => ?_, hQ, hK⟩
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact hX.radius_pos l
  | right i => rw [Fin.append_right]; exact hc i

end Enrichment

end

end Singularity.Charts
