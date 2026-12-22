/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisEnrichExists
import Singularity.Charts.Proof.AxisEnrichMerge
import Singularity.Charts.Proof.PolynomialReduction

/-!
# The corank step for ground-fixing flows, from two open steps

The corank step with polynomial models (`Charts.PolynomialPushStepK₀`, Section 21.3, Part 4,
moves 1 to 5) for ground-fixing flows follows from two steps that are not yet proved. Each is
stated as a proposition, and the assembly of the step from them is proved here.

* `Charts.GaussAdjoinFull`: a Gauss extension of positive radii of a full field is full.
* `Charts.TowerRecordDescent`: moves 1 to 5 on a configuration with axis data, with a conclusion
  at the axes.

**The assembly.** A configuration `X` is enriched to `X⁺` by axis variables `b`
(`Charts.Enrichment.exists_enrichment`). `K(b)` is full by `GaussAdjoinFull`, so `X⁺` is a
configuration with polynomial models and axis data, with `K₀` that of `X`. The sets `R_l` of the
axis data lie in `K` (`Charts.Enrichment.R_le`), its formal flows are the `α_l`, and the axis block
fixes the Gauss tuple `b` over `K`. `TowerRecordDescent` gives a Hensel push `X''` of `X⁺` of
smaller corank. Then `X''` is a Hensel push of `X` (`Enrichment.isAlgPushOf`), and a conclusion of
`X''` gives one of `X⁺` at the axes, hence one of `X` (`Enrichment.isConclusionAt_mergeAt`).

## Main results

* `Charts.polynomialPushStepK₀_groundFixing_of`: the corank step from the two steps.
* `Charts.stableChartPerfectInDim_of_groundFixing_of`: the perfect form of Statement C from them.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k]

/-! ### The two open steps -/

variable (k) in
/-- **Fullness of a Gauss extension** (hC table, row 2). Let `κ` be algebraically closed of large
transcendence degree over `k`. If `L` is full, finitely generated over `k` and has local
monomialization, and `b` is a Gauss tuple over `L` of positive radii, then `L(b)` is full
(Definition 20.1.6). This is the fullness of `K(b)` for the axis variables `b` of the enrichment
(item SC14 of Section 21.3). It transcribes `isFull_adjoinTuple` of the IAS proof. -/
def GaussAdjoinFull : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    ∀ (L : IntermediateField k (HahnSeries ℝ κ)) {d : ℕ} (b : Fin d → HahnSeries ℝ κ)
      (c : Fin d → ℝ≥0), IsFull L → L.FG → HasLM L → IsGaussTuple L b c → (∀ i, 0 < c i) →
        IsFull (adjoinTuple L b)

variable (k) in
/-- **Moves 1 to 5 on a configuration with axis data** (hC table, rows 5c, 6, 9 and 10;
Section 21.3, Part 4, moves 1 to 5). Let `Y` be a configuration with polynomial models, axis data
and `cork(K₀) > 0`. Let the sets `R_l` of the axis data lie in `K(a)^h`, let the formal flows
`β_l` have polynomial models, and let `K = L(w)` for a Gauss tuple `w` over `L` of positive radii
that the flows `g_{fam l}` fix. Then `Y` has a Hensel push `X''`
(`Charts.Configuration.IsAlgPushOf`) that is again a configuration with polynomial models, with
`cork(K₀'') < cork(K₀)`, such that a conclusion of `X''` gives a conclusion of `Y` at the axes:
the formal flow `α_l` is rescaled by `T_{var l}` of radius `ρ(α_l)` for `l` in a set `τ`, the
tight axes, and by `u_{ℓ(l)}` otherwise. The three hypotheses on the axis data hold for the axis
data of an enrichment (`Charts.Enrichment.axisData`), and the proof carries them to the
configuration with start data. Its proof adjoins start data to `Y`, builds a tower record and a
push along it together with the later configuration, and descends a conclusion along the push.
It transcribes the step of `inductionStepHahn_of_backwardStability` of the IAS proof
(`CorankInductionReduction.lean`, lines 114 to 120: the start element, then the output of smaller
corank), with the tower and the pushed valuation of `ExistsTowerAndPushedValuation`
(`PushedToricRefinement.lean`, lines 14 to 35), and the conclusion carried back to `Y`. -/
def TowerRecordDescent (n : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    ∀ Y : Configuration k κ, Y.IsConfiguration (groundFixingFlows k κ) n →
      Y.HasPolynomialModels → ∀ hax : Y.AxisData,
      (∀ l, (hax.R l : Set (HahnSeries ℝ κ)) ⊆ henselization (adjoinTuple Y.field Y.a)) →
      (∀ l, (hax.β l).HasPolynomialModel) →
      (∃ (r : ℕ) (w : Fin r → HahnSeries ℝ κ) (c : Fin r → ℝ≥0), IsGaussTuple hax.L w c ∧
        (∀ i, 0 < c i) ∧ Y.field = adjoinTuple hax.L w ∧ ∀ l i, Y.g (hax.fam l) (w i) = w i) →
      0 < corank Y.K₀ →
      ∃ X'' : Configuration k κ, X''.IsConfiguration (groundFixingFlows k κ) n ∧
        X''.HasPolynomialModels ∧ Y.IsAlgPushOf X'' ∧ corank X''.K₀ < corank Y.K₀ ∧
        ((∃ S'' : X''.Conclusion, S''.IsConclusion (groundFixingFlows k κ)) →
          ∃ (τ : Fin Y.m → Bool) (S : Y.Conclusion),
            S.IsConclusionAt (groundFixingFlows k κ)
              (fun l => if τ l then Y.T (hax.var l) else S.u (S.ℓ l))
              (fun l => if τ l then (Y.α l).radius else S.c (S.ℓ l)))

/-! ### The assembly -/

/-- **The corank step for ground-fixing flows** (Section 21.3, Part 4, moves 1 to 5), from the
fullness of Gauss extensions and moves 1 to 5 on the enriched configuration. -/
theorem polynomialPushStepK₀_groundFixing_of {p n : ℕ} [Fact p.Prime] [CharP k p]
    (hFull : GaussAdjoinFull k) (hTower : TowerRecordDescent k n) :
    PolynomialPushStepK₀ k n (groundFixingFlows k) := by
  intro κ _ _ _ h0 h1 X hX hpoly hc
  -- the enriched configuration `X⁺`, with `K₀` that of `X`
  obtain ⟨E⟩ := Enrichment.exists_enrichment (p := p) (G := groundFixingFlows k κ) h0 h1
    (fun _ hg => hg.1) (fun _ _ hg hτ hτk => groundFixingFlows_trans hg hτ hτk)
    groundFixingFlows_refl hX hpoly
  have hind := E.algebraicIndependent hX
  have hXe := E.isConfiguration hind hX (hFull κ h0 h1 X.field E.b _ hX.full hX.fg_field
    (hX.hasLM_field fun _ hg => hg.1) E.gaussK hX.radius_pos)
  have hMe := E.hasPolynomialModels hind hpoly
  -- the three facts on the axis data of `X⁺`: `R_l ⊆ K ⊆ K(b)(a)^h`, the polynomial models of
  -- the `α_l`, and the Gauss tuple `b` over `K` with `K(b)` the field of `X⁺`, fixed by the axes
  have hR : ∀ l, ((E.axisData hind hX).R l : Set (HahnSeries ℝ κ)) ⊆
      henselization (adjoinTuple (E.toConfiguration hind).field (E.toConfiguration hind).a) :=
    fun l _ hx => subset_henselization _
      (le_adjoinTuple _ _ ((E.axisData hind hX).le (E.R_le l hx)))
  have hfix : ∀ l i, (E.toConfiguration hind).g ((E.axisData hind hX).fam l) (E.b i) = E.b i :=
    fun (l : Fin X.m) i => by
      show Fin.append E.gOld (Fin.append E.gAx E.gTor)
        (Fin.natAdd X.q (Fin.castAdd X.m l)) (E.b i) = E.b i
      rw [Fin.append_right, Fin.append_left]
      exact E.ax_fix l i
  -- moves 1 to 5 on `X⁺`
  obtain ⟨X'', hX'', hM'', hpush, hlt, hdesc⟩ :=
    hTower κ h0 h1 _ hXe hMe (E.axisData hind hX) hR (fun l => hpoly l)
      ⟨_, E.b, _, E.gaussK, hX.radius_pos, E.field_toConfiguration hind, hfix⟩ hc
  refine ⟨X'', hX'', hM'', E.isAlgPushOf hX hind hpush, hlt, fun hS'' => ?_⟩
  -- the merge of a conclusion of `X⁺` at the axes back to `X`
  obtain ⟨τ, S, hS⟩ := hdesc hS''
  have hvar : ∀ l, (E.toConfiguration hind).T ((E.axisData hind hX).var l) = E.b l :=
    E.T_toConfiguration_axisVar hind
  have hrad : ∀ l, ((E.toConfiguration hind).α l).radius = (X.α l).radius :=
    E.radius_toConfiguration hind hX
  simp only [hvar, hrad] at hS
  let τ' : Fin X.m → Prop := fun l => τ l = true
  let _ : DecidablePred τ' := fun l => instDecidableEqBool (τ l) true
  exact ⟨_, E.isConclusionAt_mergeAt hind hX τ' hS⟩

/-- **The perfect form of Statement C from the two open steps.** SC21
(`Charts.stableChartPerfectInDim_of_polynomialPushStep`) with the corank step of
`Charts.polynomialPushStepK₀_groundFixing_of` over every perfect field of characteristic `p`. -/
theorem stableChartPerfectInDim_of_groundFixing_of {p n : ℕ} [Fact p.Prime]
    (hFull : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], GaussAdjoinFull k)
    (hTower : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], TowerRecordDescent k n) :
    StableChartPerfectInDim.{u} p n :=
  stableChartPerfectInDim_of_polynomialPushStep fun k _ _ _ =>
    polynomialPushStepK₀_groundFixing_of (hFull k) (hTower k)

end Singularity.Charts
