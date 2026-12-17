/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.CentredExtend
import Singularity.Charts.Proof.PushCloseLift

/-!
# The flow at a point that is `Q` on `K` is isometric

Let `P` be a push over a tower record `R`, with `τ = s′ / u`, and `π` a centred point of the
product chart of `C₂` that is `Q` on the ring of `C₂` in `K` and fixes `a`. For a family `t` with
flow `g`, the extension `Q̂` of `π` to `H(C₂, a)` satisfies `Q̂ (g y) = J (π y)` for `y` in the
product chart of `C₁`, for an isometric `k`-automorphism `J` of `Ω`. So `|Q̂ (g y)| = |π y|`.

The large model, local monomialization of `K`, the Gauss property of `a` over `K`, the bound
`trdeg K(a) ≤ ℵ₀` and the centredness of `π` are hypotheses of the statements here. They are
forwarded to the later parts of item C-S4.

## Main statements

* `Charts.Tower.restrictChartPt_comp`: restriction commutes with an endomorphism of `Ω`.
* `Charts.Tower.restrictChartPt_apply_eq`: the restriction at `y` is `π x` when `x` and `y` agree
  in `Ω`.
* `Charts.Descent.PushView.IsPushCoreView.exists_flow_eq_twist`: an isometry equal to the flow on
  `K(a)` that takes `τ` to a zero `s` of the twist system.
* `Charts.Tower.TowerData.mφ_basePt_eq`: the family move of the base point as a point of `C₂`.
* `Charts.Descent.PushView.IsPushCoreView.exists_extendToHensel_flow_eq`: `Q̂ ∘ g = J ∘ π`.
* `Charts.Descent.PushView.IsPushCoreView.absVal_extendToHensel_flow`: `|Q̂ (g y)| = |π y|`.

## The proofs

Let `W = mΘ false τ (mφ false (mΘ true s (mφ true P₀)))` with `P₀` the base point. It is close to
`P₀` (`close_k`), so `mΘ true τ W = j₁ ∘ π` for an isometry `j₁`
(`Charts.Descent.PushView.IsPushCoreView.exists_mΘ_eq_of_close`). Undoing two moves gives
`mΘ true s (mφ true P₀) = mφ true (j₁ ∘ π)`. The left side is `j₂ ∘ π` by the letter move at
`j₂` (`Charts.Descent.PushView.IsPushCoreView.mΘ_comp_isometry`), and the right side is
`j₁ ∘ Q̂ ∘ g` by the pull of the family move, so `J = j₁⁻¹ j₂`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- Restricting `j` after a point `π` of the product chart of `C′` to the product chart of `C` is
`j` after the restriction of `π`. -/
theorem Tower.restrictChartPt_comp {C C' : Chart k κ} {N : ℕ} {a : Fin N → Ω}
    (h : C.ring ≤ C'.ring) (j : Ω →ₐ[k] Ω) (π : Tower.ChartPt C' a) :
    Tower.restrictChartPt (j.comp π) h = j.comp (Tower.restrictChartPt π h) :=
  AlgHom.ext fun f => (Tower.restrictChartPt_apply _ h f).trans ((AlgHom.comp_apply _ _ _).trans
    ((congrArg j (Tower.restrictChartPt_apply π h f).symm).trans (AlgHom.comp_apply _ _ _).symm))

/-- The restriction of `π` at `y` is `π` at every point of the product chart of `C′` with the same
value as `y`. -/
theorem Tower.restrictChartPt_apply_eq {C C' : Chart k κ} {N : ℕ} {a : Fin N → Ω}
    (π : Tower.ChartPt C' a) (h : C.ring ≤ C'.ring) (y : (Monomialization.productChart C a).ring)
    (x : (Monomialization.productChart C' a).ring) (hx : (x : Ω) = y) :
    Tower.restrictChartPt π h y = π x :=
  (Tower.restrictChartPt_apply π h y).trans
    (congrArg π (Subtype.ext ((Subtype.coe_mk _ _).trans hx.symm)))

namespace Tower.TowerData

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} (R : TowerData p K a FF ℓA)

/-- The family move of the base point is the restriction to the product chart of `C₁` of `j`
after the inclusion of the product chart of `C₂`, for every `j` equal to the flow of `t` on
`K(a)`. -/
theorem mφ_basePt_eq (t : Fin n) (j : Ω →ₐ[k] Ω)
    (hj : ∀ x : adjoinTuple K a, j x = (FF t).flow true x) :
    R.mφ t true R.basePt = restrictChartPt (j.comp (Monomialization.productChart R.C₂ a).ring.val)
      (R.h₂ true).dom.ring_le := by
  have hlev : R.basePt ∈ R.Lev 1 := R.lev_anti (by norm_num : 1 ≤ 6) R.basePt_mem_lev
  refine R.eq_restrictChartPt_comp _
    (((FF t).toAlgEquiv : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) j hj (fun f => ?_)
    (fun i => ((R.coord_eq _ hlev i).2.2 t true).trans ((R.basePt_apply _).trans (coe_aPt _ _ _)))
    fun i => (FF t).map_param i
  rw [R.mφ_basePt, coe_chartPtIncl]
  exact congrArg (FF t).g (IntermediateField.coe_inclusion (le_adjoinTuple K a) (f : K)).symm

end Tower.TowerData

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The flow moves `τ` to a twist zero.** On a push, with `τ = s′ / u` and `g` the flow of the
family `t`, there are `s` with `(s, τ)` a zero of the twist system of `t` and `|s_i| ≤ 1 / r`, and
an isometric `k`-automorphism `j` of `Ω` equal to `g` on `K(a)` with `j τ = s`. -/
theorem exists_flow_eq_twist [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] (hk : IsLarge k κ)
    (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0) (t : Fin n) :
    ∃ s : Fin R.e → Ω,
      (∀ i, MvPolynomial.eval (Sum.elim s fun j => P.s' j / P.u) (twistPoly p (R.c t) i) = 0) ∧
      (∀ i, absVal (s i) ≤ P.r⁻¹) ∧ ∃ j : Ω ≃ₐ[k] Ω, (∀ z, absVal (j z) = absVal z) ∧
        (∀ x : adjoinTuple K a, j x = (FF t).flow true x) ∧ ∀ i, j (P.s' i / P.u) = s i := by
  obtain ⟨s, hz, hs, hg⟩ := hP.exists_twistPoly_eq_zero_gauss t
  obtain ⟨j, hj, hjF, hjτ⟩ := hk.exists_isIsometric_of_isGaussTuple hF hP.isGaussTuple_div_u
    (fun _ => inv_pos.2 hP.r_pos) hg
  exact ⟨s, hz, hs, AlgEquiv.ofRingEquiv (f := j) fun c =>
    (hjF (algebraMap k _ c)).trans ((FF t).fixesGround c), hj, hjF, hjτ⟩

/-- **The flow at a point that is `Q` on `K`.** On a push, let `π` be a centred point of the
product chart of `C₂` that is `Q` on the ring of `C₂` in `K` and fixes `a`. For the flow `g` of the
family `t`, the extension of `π` to `H(C₂, a)` at `g y` is `J (π y)` for an isometric `J`. -/
theorem exists_extendToHensel_flow_eq [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (hLM : HasLM K) (hk : IsLarge k κ) (ha : IsGaussTuple K a fun _ => 1)
    (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0) {π : ChartPt R.C₂ a}
    (hπ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π)
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (ha₂ : ∀ i (x : (Monomialization.productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i)
    (t : Fin n) :
    ∃ J : Ω ≃ₐ[k] Ω, (∀ z, absVal (J z) = absVal z) ∧
      ∀ (y : (Monomialization.productChart R.C₁ a).ring) (f' : chartHenselSubring R.C₂ a),
        (f' : Ω) = (FF t).flow true y →
          extendToHensel π f' = J (restrictChartPt π (R.h₂ true).dom.ring_le y) := by
  -- The restriction `π₁` of `π` is `Q` on the ring of `C₁` in `K` and fixes `a`.
  have hK₁ : ∀ f : chartSub K R.C₁,
      restrictChartPt π (R.h₂ true).dom.ring_le (chartPtIncl K R.C₁ a f) = P.QK (f : K) :=
    fun f => (restrictChartPt_apply_eq π _ _
      (chartPtIncl K R.C₂ a ⟨(f : K), mem_chartSub.2 ((R.h₂ true).ring_le (mem_chartSub.1 f.2))⟩)
      (((coe_chartPtIncl K R.C₂ a _).trans
        (congrArg Subtype.val (Subtype.coe_mk (f : K) _))).trans
        (coe_chartPtIncl K R.C₁ a f).symm)).trans
      ((hK _).trans (congrArg P.QK (Subtype.coe_mk _ _)))
  have ha₁ : ∀ i, restrictChartPt π (R.h₂ true).dom.ring_le (aPt R.C₁ a i) = a i := fun i =>
    (restrictChartPt_apply π _ _).trans (ha₂ i _ ((Subtype.coe_mk _ _).trans (coe_aPt R.C₁ a i)))
  generalize hπ₁ : restrictChartPt π (R.h₂ true).dom.ring_le = π₁ at hK₁ ha₁ ⊢
  -- Levels and bounds.
  obtain ⟨s, hz, hs, j₂, hj₂, hj₂F, hj₂τ⟩ := hP.exists_flow_eq_twist hk hF t
  have hτ : ∀ i, absVal (P.s' i / P.u) ≤ R.ρ := fun i =>
    (hP.isGaussTuple_div_u.absVal_eq i).trans_le hP.inv_r_lt_ρ.le
  have hsρ : ∀ i, absVal (s i) ≤ R.ρ := fun i => (hs i).trans hP.inv_r_lt_ρ.le
  have h6 := R.basePt_mem_lev
  have h5 : R.mφ t true R.basePt ∈ R.Lev 5 := (R.m_lev 5 (by norm_num) _ h6).2.1 t true
  have h4 : R.mΘ true s (R.mφ t true R.basePt) ∈ R.Lev 4 :=
    (R.m_lev 4 (by norm_num) _ h5).1 true s hsρ
  have h3 : R.mφ t false (R.mΘ true s (R.mφ t true R.basePt)) ∈ R.Lev 3 :=
    (R.m_lev 3 (by norm_num) _ h4).2.1 t false
  -- The close point and the two isometries.
  obtain ⟨j₁, hj₁, hW⟩ := hP.exists_mΘ_eq_of_close hLM hk ha hF
    (R.close_k _ (R.lev_anti (by norm_num : 5 ≤ 6) h6) t s _ hsρ hτ (R.psi_basePt t hz)) π₁ hK₁ ha₁
  have hX := ((R.m_inv _ (R.lev_anti (by norm_num : 2 ≤ 3) h3) false).1 _ hτ).symm.trans hW
  have hY := ((R.m_inv _ (R.lev_anti (by norm_num : 2 ≤ 4) h4) false).2 t).symm.trans
    (congrArg (R.mφ t true) hX)
  have hY₂ : R.mΘ true s (R.mφ t true R.basePt) = (j₂ : Ω →ₐ[k] Ω).comp π₁ :=
    (congrArg (R.mΘ true s) (R.mφ_basePt_eq t (j₂ : Ω →ₐ[k] Ω) hj₂F)).trans
      ((congrArg (fun s => R.mΘ true s _) (funext fun i => (hj₂τ i).symm)).trans
        (hP.mΘ_comp_isometry (j₂ : Ω →ₐ[k] Ω) hj₂ π₁ hK₁ ha₁))
  have hπ' := (hπ.existsUnique_extend_chartHensel R.mono.2.1.toIsRegularLocalChart ha
    fun i => (ha.absVal_eq i).le).exists
  have hres : (j₁ : Ω →ₐ[k] Ω).comp π₁ =
      restrictChartPt ((j₁ : Ω →ₐ[k] Ω).comp π) (R.h₂ true).dom.ring_le :=
    ((restrictChartPt_comp (R.h₂ true).dom.ring_le (j₁ : Ω →ₐ[k] Ω) π).trans
      (congrArg (fun x => (j₁ : Ω →ₐ[k] Ω).comp x) hπ₁)).symm
  refine ⟨j₂.trans j₁.symm, fun z => ?_, fun y f' hf' => ?_⟩
  · rw [AlgEquiv.trans_apply, ← hj₁ (j₁.symm (j₂ z)), AlgEquiv.apply_symm_apply, hj₂]
  have e : j₂ (π₁ y) = j₁ (extendToHensel π f') :=
    (AlgHom.comp_apply (j₂ : Ω →ₐ[k] Ω) π₁ y).symm.trans <|
      (DFunLike.congr_fun (hY₂.symm.trans hY) y).trans <|
      (DFunLike.congr_fun (congrArg (R.mφ t true) hres) y).trans <|
        (R.mφ_pull _ (hπ.comp_isometry (j₁ : Ω →ₐ[k] Ω) hj₁) t true y f' hf').trans <|
          (RingHom.congr_fun (extendToHensel_comp hπ' (j₁ : Ω →ₐ[k] Ω) hj₁) f').trans
            (RingHom.comp_apply _ _ _)
  rw [AlgEquiv.trans_apply, e, AlgEquiv.symm_apply_apply]

/-- **The norm form.** Under the hypotheses of `exists_extendToHensel_flow_eq`, the extension of
`π` to `H(C₂, a)` at `g y` has the absolute value of `π y`. -/
theorem absVal_extendToHensel_flow [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (hLM : HasLM K) (hk : IsLarge k κ) (ha : IsGaussTuple K a fun _ => 1)
    (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0) {π : ChartPt R.C₂ a}
    (hπ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π)
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (ha₂ : ∀ i (x : (Monomialization.productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i)
    (t : Fin n) (y : (Monomialization.productChart R.C₁ a).ring)
    (f' : chartHenselSubring R.C₂ a) (hf' : (f' : Ω) = (FF t).flow true y) :
    absVal (extendToHensel π f') = absVal (restrictChartPt π (R.h₂ true).dom.ring_le y) := by
  obtain ⟨J, hJ, hJeq⟩ := hP.exists_extendToHensel_flow_eq hLM hk ha hF hπ hK ha₂ t
  rw [hJeq y f' hf', hJ]

end PushView.IsPushCoreView

end Descent

end Singularity.Charts
