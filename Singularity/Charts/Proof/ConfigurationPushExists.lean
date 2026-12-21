/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ConfigurationLaterFlows
import Singularity.Charts.Proof.ConfigurationPush
import Singularity.Charts.Proof.PushFamilies
import Singularity.Charts.Proof.PushGroupLaw
import Singularity.Charts.Proof.PushLetterFlow
import Singularity.Charts.Proof.PushParams

/-!
# The push of a configuration: existence over a tower record

A configuration `X` has a push (`Charts.Configuration.PushData.IsPush`) along every tower record
`R` over `(K, a)` whose families realize the flows of `X` and which has at least one parameter,
once the image `Q(K(u))` of every core view of `R` has the LM property
(`Charts.Configuration.IsConfiguration.exists_push_of_tower`). The tower record is an input: its
existence is move 1 of the step, `Charts.Tower.ExistsStableTower`, and this file proves moves 2
and 3 from it.

**The core.** The radius `r` and the Gauss tuple `(u, s', c)` come from
`Charts.Tower.TowerData.exists_pushParams`, the embedding `Q` of `K(u)` from
`Charts.Tower.TowerData.exists_pushQ`, and the drop of the corank of `Q(K)` from
`Charts.Tower.TowerData.corank_lt_of_pushQ`
(`Charts.Configuration.IsConfiguration.exists_pushCore`).

**The families.** Take the centred point `π` on `C₂` that is `Q` on `K` and fixes `a`. The
pushed families come from `π`, and `π` is their push point. The pushed letter flow is the lift
`T₂` at `c / u` over `Q`, and it has a group law over `Q(K₀)(Q(T), u)`. Both are allowed, since
they are isometric and fix `k`. The image `Q(K(u))` is full by `Charts.isFull_fieldRange_of_push`
(`Charts.Configuration.IsConfiguration.exists_pushFamilies`).

**The flows.** Each `α_l` moves to `Q(K)` along `Q`, as in `Charts.FormalFlow.transportOf`, and
then to `Q(K)(u)` by fixing `u`, which is transcendental over `Q(K)`; law constants in `k` stay
in `k` (`Charts.Configuration.IsConfiguration.exists_laterFlows`).

## Main statements

* `Charts.Configuration.IsConfiguration.exists_pushCore`,
  `Charts.Configuration.IsConfiguration.exists_pushFamilies`: the core and the families of a push.
* `Charts.Configuration.IsConfiguration.exists_laterFlows`: the later formal flows.
* `Charts.Configuration.IsConfiguration.exists_push_of_tower`: a push of a configuration along a
  tower record, with the chart `C₂` of the record.
* `Charts.Configuration.IsConfiguration.exists_push_of_tower_proj`: the same push, whose tower
  record has the charts `C₁`, `C₂`, the constant `ρA` and the element `νA` of the given record.
-/

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Configuration

open Tower Letter

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {X : Configuration k κ}

/-- **The core of a push**: over a tower record of a configuration there is a view whose core
conditions hold. Its families are not read. -/
theorem IsConfiguration.exists_pushCore (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) (hX : X.IsConfiguration G n) {p : ℕ}
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} (R : TowerData p X.field X.a FF ℓA) :
    ∃ V : Descent.PushView R, V.IsPushCoreView := by
  obtain ⟨r, u, s', c, hr, hr1, hρr, hlog, hgauss, hus⟩ := R.exists_pushParams h0 h1 hX.fg_field
  obtain ⟨Q, hQu, hQ⟩ := R.exists_pushQ hr hρr hus
  exact ⟨⟨u, r, s', c, Q, fun _ => RingEquiv.refl Ω, RingEquiv.refl Ω⟩, hr, hr1, hρr, hlog, hgauss,
    hQu, hQ, R.corank_lt_of_pushQ hX.fg_field hr hr1 hρr hlog hus Q hQ⟩

/-- **The families of a push**: over the core of a push whose image `Q(K(u))` has the LM property
there are pushed families and a pushed letter flow satisfying the family conditions, and
`Q(K₀)(Q(T), u)` is full. -/
theorem IsConfiguration.exists_pushFamilies [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP k p]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (h1 : Cardinal.mk k < Algebra.trdeg k κ)
    (hX : X.IsConfiguration G n) (hG : ∀ g, IsIsometric g → FixesGround k g → G g)
    (hG' : ∀ g, G g → IsIsometric g) {FF : Fin X.q → Bridge.IsometricFamily X.field X.a}
    {nA : ℕ} {ℓA : Fin nA → HenselianPointAction X.field 1} {R : TowerData p X.field X.a FF ℓA}
    {V : Descent.PushView R} (hV : V.IsPushCoreView) (hLMQ : HasLM V.Q.fieldRange) :
    ∃ (g₁ : Fin X.q → Ω ≃+* Ω) (gΘ : Ω ≃+* Ω), X.IsPushFamilies G (V.withFlows g₁ gΘ) ∧
      IsFull (X.pushField V.Q) := by
  have hLM := hX.hasLM_field hG'
  have hKfg := hX.fg_field
  obtain ⟨π, hπ, hK, ha₂⟩ := hV.exists_centredPt hX.gauss
  obtain ⟨g₁, hg₁, hg₁fix, hg₁Q, hg₁flow⟩ :=
    hV.exists_pushedFamilies h0 h1 hLM hKfg hX.gauss hπ hK ha₂
  have hF := trdeg_adjoinTuple_le_aleph0 (Monomialization.trdeg_lt_aleph0_of_fg hKfg).le X.a
  obtain ⟨gΘ, hgΘ, hgu, hgeq, hgfix⟩ :=
    hV.exists_gΘ (isLarge_model (p := p) h0 h1) hLM hLMQ hX.gauss hF
  have hu1 : absVal V.u < 1 :=
    (by simpa using hV.isGaussTuple_us.absVal_eq 0 : absVal V.u = V.r).trans_lt hV.r_lt_one
  have hfull := isFull_fieldRange_of_push X.field (adjoinTuple X.field X.a) R.C₁ R.C₃ V.u V.Q hLM
    R.mono.1 R.mono.2.2.1.toIsRegularLocalChart (Bridge.logJacInf_pos hLM hX.full R.mono.1)
    R.ring_C₁_subset_C₃ R.isMonomial_C₃_of_C₁ (hV.Q_u (adjoinParam X.field V.u) rfl)
    hV.absVal_Q_of_isMonomial
    (by obtain ⟨_, _, h⟩ := hV.isPushSeries; exact ⟨_, _, _, _, _, _, h⟩)
    hV.absVal_Q_le_one hu1 hLMQ (pushedJacobianBound_of_isGaussTuple hX.gauss fun _ => one_pos)
  refine ⟨g₁, gΘ,
    { g₁_iso := hg₁
      g₁_fix := hg₁fix
      g₁_Q := hg₁Q
      gΘ_iso := hgΘ
      gΘ_u := hgu
      gΘ_eq := hgeq
      g₁_mem := fun t => hG _ (hg₁ t).1 (hg₁ t).2
      gΘ_mem := hG _ hgΘ.1 hgΘ.2
      gΘ_law := hasGroupLaw_gΘ V hV hLM hLMQ hX.gauss hgΘ hgu hgeq hgfix
      gΘ_fix := hgfix
      pushPoint := ⟨π, hK, ha₂, hg₁flow⟩ }, ?_⟩
  rw [pushField_eq V hV]
  exact hfull

/-- The later formal flows of a push: `α'_l` has the cap of `α_l`, moves `Q(f)` as `α_l` moves
`f`, fixes `u`, and has a law constant in `k`. -/
theorem IsConfiguration.exists_laterFlows (hX : X.IsConfiguration G n) {p : ℕ}
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} {R : TowerData p X.field X.a FF ℓA}
    {V : Descent.PushView R} (hV : V.IsPush) :
    ∃ α' : Fin X.m → FormalFlow (X.pushField V.Q), ∀ l, (α' l).cap = (X.α l).cap ∧
      (∀ f ∈ X.field, ∀ e, seriesCoeff (X.pushField V.Q) (α' l).toAlgHom e (pushFun V.Q f) =
        pushFun V.Q (seriesCoeff X.field (X.α l).toAlgHom e f)) ∧
      (α' l).toAlgHom (ofAmbient _ V.u) = PowerSeries.C (ofAmbient _ V.u) ∧
      ∃ x : k, (α' l).lawConst = algebraMap k _ x :=
  exists_laterFlows_of_lawConst hV hX.lawConst_mem

/-- **Moves 2 and 3, with the record.** As `IsConfiguration.exists_push_of_tower`, and the tower
record of the push is `R`: it has the charts `C₁` and `C₂`, the constant `ρA` and the element `νA`
of `R`. -/
theorem IsConfiguration.exists_push_of_tower_proj [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
    [CharP k p] (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) (hX : X.IsConfiguration G n)
    (hG : ∀ g, IsIsometric g → FixesGround k g → G g) (hG' : ∀ g, G g → IsIsometric g)
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} (hFF : ∀ t, (FF t).g = X.g t) {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} (R : TowerData p X.field X.a FF ℓA)
    (he : 1 ≤ R.e)
    (hLMQ : ∀ V : Descent.PushView R, V.IsPushCoreView → HasLM V.Q.fieldRange) :
    ∃ P : X.PushData, P.IsPush G ∧ P.R.C₁ = R.C₁ ∧ P.R.C₂ = R.C₂ ∧ P.R.ρA = R.ρA ∧
      ((P.R.νA : X.field) : Ω) = R.νA ∧
      ∀ l, ∃ x : k, (P.α' l).lawConst = algebraMap k _ x := by
  obtain ⟨V, hV⟩ := hX.exists_pushCore h0 h1 R
  obtain ⟨g₁, gΘ, hF, hfull⟩ := hX.exists_pushFamilies h0 h1 hG hG' hV (hLMQ V hV)
  have hV' := (V.isPushCoreView_withFlows g₁ gΘ).2 hV
  have hP := isPush_of_core_families hV' hF
  obtain ⟨α', hα'⟩ := hX.exists_laterFlows hP
  let P : X.PushData := ⟨p, FF, nA, ℓA, R, V.withFlows g₁ gΘ, α'⟩
  exact ⟨P, ⟨hP, hFF, he, hF.g₁_mem, hF.gΘ_mem, hF.gΘ_law, hF.gΘ_fix, hF.pushPoint,
    fun l => (hα' l).1, fun l => (hα' l).2.1, fun l => (hα' l).2.2.1,
    hV'.isGaussTuple_later hX.gauss, hfull, P.corank_laterK₀_lt hX hG' hV'⟩, rfl, rfl, rfl, rfl,
    fun l => (hα' l).2.2.2⟩

/-- **Moves 2 and 3.** A configuration has a push along every tower record over `(K, a)` with at
least one parameter whose families realize its flows, if the image `Q(K(u))` of every core view
of the record has the LM property, and the push keeps the chart `C₂` of the record. -/
theorem IsConfiguration.exists_push_of_tower [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP k p]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (h1 : Cardinal.mk k < Algebra.trdeg k κ)
    (hX : X.IsConfiguration G n) (hG : ∀ g, IsIsometric g → FixesGround k g → G g)
    (hG' : ∀ g, G g → IsIsometric g)
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} (hFF : ∀ t, (FF t).g = X.g t) {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction X.field 1} (R : TowerData p X.field X.a FF ℓA)
    (he : 1 ≤ R.e)
    (hLMQ : ∀ V : Descent.PushView R, V.IsPushCoreView → HasLM V.Q.fieldRange) :
    ∃ P : X.PushData, P.IsPush G ∧ P.R.C₂ = R.C₂ ∧
      ∀ l, ∃ x : k, (P.α' l).lawConst = algebraMap k _ x := by
  obtain ⟨P, hP, -, hC₂, -, -, hlaw⟩ := hX.exists_push_of_tower_proj h0 h1 hG hG' hFF R he hLMQ
  exact ⟨P, hP, hC₂, hlaw⟩

end Configuration

end

end Singularity.Charts
