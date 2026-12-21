/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentPushInputs
import Singularity.Charts.Proof.ConfigurationPushExists
import Singularity.Charts.ModelLarge
import Singularity.Charts.Tower.StableTower

/-!
# A push of a configuration is a descent push

A push of a configuration (`Charts.Configuration.PushData.IsPush`) is a descent push
(`Charts.Descent.PushView.IsDescentPush`) once the tower record has `Θi` inverse to `Θ`. The
other inputs of the adapter `Charts.Configuration.PushData.IsPush.isDescentPush` come from the
push itself: the push point is centred and carries the backward families, the pushed letter flow
has the backward lift as inverse, and the large model gives a torus flow along `u`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.exists_torus_u`: an isometric flow that fixes `Q(K)` and
  `(a, c)` and sends `u` to `u (1 + (a, c)_l)`.
* `Charts.Configuration.PushData.IsPush.isDescentPush_of_inv`: a push of a configuration whose
  tower record has `Θi` inverse to `Θ` is a descent push.
* `Charts.Configuration.IsConfiguration.exists_descentPush_of_tower`: the push of
  `Charts.Configuration.IsConfiguration.exists_push_of_tower_proj`, which is also a descent push
  and keeps the group law compatibility of the record.
-/

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent.PushView.IsPushCoreView

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

/-- **The torus flow along `u`.** On a push with `K` finitely generated and `a` Gauss of radius `1`
over `K`, for every index `l` of `(a, c)` there is an isometric automorphism of `Ω` that fixes
`Q(K)` and `(a, c)` and sends `u` to `u (1 + (a, c)_l)`. -/
theorem exists_torus_u [IsAlgClosed κ] {q : ℕ} [Fact q.Prime] [CharP k q]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (h1 : Cardinal.mk k < Algebra.trdeg k κ)
    {P : PushView R} (hP : P.IsPushCoreView) (hKfg : K.FG) (ha : IsGaussTuple K a fun _ => 1)
    (l : Fin (N + R.e)) :
    ∃ g : Ω ≃+* Ω, IsIsometric g ∧ (∀ f ∈ P.field, g f = f) ∧
      (∀ i, g (Fin.append a P.c i) = Fin.append a P.c i) ∧
      g P.u = P.u * (1 + Fin.append a P.c l) := by
  have hF : Algebra.trdeg k P.field ≤ Cardinal.aleph0 :=
    ((AlgEquiv.ofInjectiveField P.QK).trdeg_eq.symm.trans_lt (trdeg_lt_aleph0_of_fg hKfg)).le
  obtain ⟨g, hg, htor, hgu⟩ := exists_isTorusFlow_of_isGaussTuple_model (p := q) h0 h1 hF
    (G := groundFixingFlows k κ) (fun _ h => h.1)
    (fun _ _ hg hτ hτk => groundFixingFlows_trans hg hτ hτk) groundFixingFlows_refl
    (fun _ => hP.r_pos) hP.isGaussTuple_u (hP.isGaussTuple_later_adjoin ha) 0 l
  exact ⟨g, hg.1.1, htor.1, hg.2.1, by simpa only [Matrix.cons_val_zero] using hgu⟩

end Descent.PushView.IsPushCoreView

namespace Configuration

open Tower Letter

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {X : Configuration k κ}

/-- **A push is a descent push.** A push of a configuration whose tower record has `Θi` inverse to
`Θ` is a descent push. -/
theorem PushData.IsPush.isDescentPush_of_inv [IsAlgClosed κ] {q : ℕ} [Fact q.Prime] [CharP k q]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (h1 : Cardinal.mk k < Algebra.trdeg k κ)
    (hX : X.IsConfiguration G n) {P : X.PushData} {G' : (Ω ≃+* Ω) → Prop} (h : P.IsPush G')
    (hinv : IsInverseAction P.R.Θ P.R.Θi) : P.V.IsDescentPush := by
  have hP := h.view.isPushCoreView
  obtain ⟨Q₂, hpt⟩ := (hasPushPoint_iff P.V).1 h.pushPoint
  have hcen := hP.isCentredPt_of_isPushPt hX.gauss hpt
  have hg₁a : ∀ t i, P.V.g₁ t (X.a i) = X.a i := fun t i => by
    have hz := (h.view.g₁_fix t).1 (Fin.castAdd P.R.e i)
    rwa [Fin.append_left] at hz
  obtain ⟨g, hg, hgF, hgz, hgu⟩ := hP.exists_torus_u (q := q) h0 h1 hX.fg_field hX.gauss
    (Fin.natAdd X.N ⟨0, h.e_pos⟩)
  exact h.isDescentPush hX.gauss ⟨Q₂, hcen, hpt, fun t f f' hf' =>
    Descent.PushView.symm_g₁_eq_extendToHensel hX.gauss h.view.g₁_iso hg₁a hcen hpt t f f' hf'⟩
    (hP.symm_gΘ_eq hX.gauss h.view.gΘ_iso h.view.gΘ_u h.gΘ_fix h.view.gΘ_eq)
    ⟨g, hg, hgF, hgz, _, hgu⟩ hinv

/-- **A descent push over a tower record.** Over a tower record of a configuration with `Θi`
inverse to `Θ`, the push of `exists_push_of_tower_proj` is also a descent push, and its record is
group law compatible when the given record is. -/
theorem IsConfiguration.exists_descentPush_of_tower [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
    [CharP k p] (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) (hX : X.IsConfiguration G n)
    (hG : ∀ g, IsIsometric g → FixesGround k g → G g) (hG' : ∀ g, G g → IsIsometric g)
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} (hFF : ∀ t, (FF t).g = X.g t) {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} (R : TowerData p X.field X.a FF ℓA)
    (he : 1 ≤ R.e)
    (hLMQ : ∀ V : Descent.PushView R, V.IsPushCoreView → HasLM V.Q.fieldRange)
    (hcompat : R.IsGroupLawCompatible) (hinv : IsInverseAction R.Θ R.Θi) :
    ∃ P : X.PushData, P.IsPush G ∧ P.V.IsDescentPush ∧ P.R.C₁ = R.C₁ ∧ P.R.C₂ = R.C₂ ∧
      P.R.ρA = R.ρA ∧ ((P.R.νA : X.field) : Ω) = R.νA ∧
      (∀ l, ∃ x : k, (P.α' l).lawConst = algebraMap k _ x) ∧ P.R.IsGroupLawCompatible := by
  obtain ⟨V, hV⟩ := hX.exists_pushCore h0 h1 R
  obtain ⟨g₁, gΘ, hF, hfull⟩ := hX.exists_pushFamilies h0 h1 hG hG' hV (hLMQ V hV)
  have hV' := (V.isPushCoreView_withFlows g₁ gΘ).2 hV
  have hP := isPush_of_core_families hV' hF
  obtain ⟨α', hα'⟩ := hX.exists_laterFlows hP
  let P : X.PushData := ⟨p, FF, nA, ℓA, R, V.withFlows g₁ gΘ, α'⟩
  have hPG : P.IsPush G := ⟨hP, hFF, he, hF.g₁_mem, hF.gΘ_mem, hF.gΘ_law, hF.gΘ_fix,
    hF.pushPoint, fun l => (hα' l).1, fun l => (hα' l).2.1, fun l => (hα' l).2.2.1,
    hV'.isGaussTuple_later hX.gauss, hfull, P.corank_laterK₀_lt hX hG' hV'⟩
  exact ⟨P, hPG, hPG.isDescentPush_of_inv (q := p) h0 h1 hX hinv, rfl, rfl, rfl, rfl,
    fun l => (hα' l).2.2.2, hcompat⟩

end Configuration

end

end Singularity.Charts
