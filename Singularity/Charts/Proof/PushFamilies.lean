/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushConjugate
import Singularity.Charts.Proof.GaussHull
import Singularity.Charts.Proof.SwapAssembly
import Singularity.Charts.Proof.ThetaPushConjugate
import Singularity.Charts.Proof.PushHenselization
import Singularity.Charts.Letter.Equivariant.Family

/-!
# The pushed families

Let `P` be a push over a tower record `R`, and `π` a centred point of the product chart of `C₂`
that is `Q` on the ring of `C₂` in `K` and fixes `a`. For a family `t` with flow `g`, the
extension `Q̂` of `π` to `H(C₂, a)` satisfies `Q̂ (g y) = J (π y)` for an isometric
`k`-automorphism `J` of `Ω`. The pushed family `g₁ t` is an isometry of `Ω` equal to `J` on
`Q(K)(a)` that fixes `(u, c)`. It is `Q̂ ∘ g` on the ring of `C₁` in `K`, and
`g₁ t (Q f) = Q' h` whenever `g f = h`, for every extension `Q'` of `Q` to `K(u)(a)` fixing `a`.

## Main statements

* `Charts.Descent.PushView.flow_conj_mem_henselization`: `J` fixes `a` and maps `Q(K)(a)` into
  its henselization.
* `Charts.Descent.PushView.IsPushCoreView.flow_conj_eq_of_algHom`: `J (Q f) = Q' h` if `g f = h`.
* `Charts.Descent.PushView.IsPushCoreView.exists_pushedFamilies`: the pushed families.

## The proofs

`g₁ t` comes from the extension of isometric embeddings over a Gauss tuple. For `g f = h`, `h`
lies in the henselization of `K(a)` and in `K(a)(u)`, so in `K(a)`. Write `h = u' / v'` over the
model `D` of the product chart of `C₂` and `f = b / s` over the model of `C₁`. Then
`u' g(s) = g(b) v'`, and applying `Q̂`, which is `Q'` on `D`, gives `J (Q f) = Q' h`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView

/-- **The flow on `Q(K)(a)`.** Let `π` be a centred point of the product chart of `C₂` that is
`Q` on the ring of `C₂` in `K` and fixes `a`, and `J` an automorphism with `Q̂ ∘ g = J ∘ π` for the
flow `g` of `t`. Then `J` fixes `a` and maps `Q(K)(a)` into its henselization. -/
theorem flow_conj_mem_henselization {P : PushView R} (ha : IsGaussTuple K a fun _ => 1)
    {π : ChartPt R.C₂ a} (hπ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π)
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (ha₂ : ∀ i (x : (Monomialization.productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i)
    {t : Fin n} {J : Ω ≃ₐ[k] Ω}
    (hJ : ∀ (y : (Monomialization.productChart R.C₁ a).ring) (f' : chartHenselSubring R.C₂ a),
      (f' : Ω) = (FF t).flow true y →
        extendToHensel π f' = J (restrictChartPt π (R.h₂ true).dom.ring_le y)) :
    (∀ i, J (a i) = a i) ∧
      ∀ x ∈ adjoinTuple P.field a, J x ∈ henselizationField (adjoinTuple P.field a) := by
  have hC := R.mono.2.1.toIsRegularLocalChart
  have hC₁ := R.mono.1.toIsRegularLocalChart
  have hπ' := (hπ.existsUnique_extend_chartHensel hC ha fun i => (ha.absVal_eq i).le).exists
  -- `J` fixes `a`.
  have ha₁ : ∀ i, restrictChartPt π (R.h₂ true).dom.ring_le (aPt R.C₁ a i) = a i := fun i =>
    (restrictChartPt_apply π _ _).trans (ha₂ i _ ((Subtype.coe_mk _ _).trans (coe_aPt R.C₁ a i)))
  have hJa : ∀ i, J (a i) = a i := fun i =>
    (congrArg J (ha₁ i).symm).trans <|
      (hJ (aPt R.C₁ a i) (inclHens R.C₂ a (aPt R.C₂ a i)) ((FF t).map_param i).symm).symm.trans <|
        ((extendToHensel_spec hπ').2 _).trans (ha₂ i _ (coe_aPt R.C₂ a i))
  -- The values of `π` lie in `Q(K)(a)`.
  have hπF : ∀ x, π x ∈ adjoinTuple P.field a := by
    refine chartPt_mem_of_mem π (fun x hx => ?_) fun i x hx => ?_
    · let f : chartSub K R.C₂ :=
        ⟨⟨(x : Ω), hC.model.2.1 hx⟩, mem_chartSub.2 (Monomialization.mem_localRing_of_mem hx)⟩
      rw [show π x = π (chartPtIncl K R.C₂ a f) from
        congrArg π (Subtype.ext (coe_chartPtIncl K R.C₂ a f).symm), hK f]
      exact le_adjoinTuple P.field a
        (show P.QK (f : K) ∈ P.field from AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · rw [ha₂ i x hx]
      exact mem_adjoinTuple P.field a i
  -- `J ∘ Q` on the ring of `C₁` in `K` is `Q̂` at flow images, and `K` is a fraction field.
  have hJK : ∀ c : chartSub K R.C₁, J (P.QK c) ∈ henselizationField (adjoinTuple P.field a) :=
    fun c => by
      rw [← restrictChartPt_chartPtIncl_eq hK c, ← hJ (chartPtIncl K R.C₁ a c)
        ⟨_, flow_mem_chartHenselSubring (FF t) true (R.g_mem t true) (chartPtIncl K R.C₁ a c).2⟩
        rfl]
      exact hπ.extendToHensel_mem_henselizationField hC ha (fun i => (ha.absVal_eq i).le) hπF _
  have hJQ : ∀ f : K, J (P.QK f) ∈ henselizationField (adjoinTuple P.field a) := fun f => by
    obtain ⟨b, hb, s, hs, -, hf⟩ := hC₁.model.2.2.1 _ f.2
    have e : f = (⟨b, hC₁.model.2.1 hb⟩ : K) / ⟨s, hC₁.model.2.1 hs⟩ :=
      Subtype.ext (hf.trans (IntermediateField.coe_div _ _).symm)
    rw [e, map_div₀, map_div₀]
    exact div_mem (hJK ⟨_, mem_chartSub.2 (Monomialization.mem_localRing_of_mem hb)⟩)
      (hJK ⟨_, mem_chartSub.2 (Monomialization.mem_localRing_of_mem hs)⟩)
  -- Close up over `Q(K)(a)` through the image of the henselization under `J⁻¹`.
  have hM : ∀ y, J y ∈ henselizationField (adjoinTuple P.field a) →
      y ∈ (henselizationField (adjoinTuple P.field a)).map (J.symm : Ω →ₐ[k] Ω) :=
    fun y hy => IntermediateField.mem_map.2 ⟨_, hy, J.symm_apply_apply y⟩
  have hle : adjoinTuple P.field a ≤
      (henselizationField (adjoinTuple P.field a)).map (J.symm : Ω →ₐ[k] Ω) := by
    refine adjoinTuple_le_of (fun y hy => ?_) fun i => hM (a i) ?_
    · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact hM _ (hJQ f)
    · rw [hJa i]
      exact le_henselizationField _ (mem_adjoinTuple _ a i)
  refine ⟨hJa, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := IntermediateField.mem_map.1 (hle hx)
  show J (J.symm z) ∈ _
  rw [J.apply_symm_apply]
  exact hz

namespace IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The flow moves `Q`** (the condition `g₁_Q`). Under the hypotheses of
`flow_conj_mem_henselization`, let `Q'` be an extension of `Q` to `K(u)(a)` that fixes `a`. If
the flow `g` of `t` takes `f ∈ K` to `h`, then `J (Q f) = Q' h`. -/
theorem flow_conj_eq_of_algHom (ha : IsGaussTuple K a fun _ => 1) {π : ChartPt R.C₂ a}
    (hπ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π)
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (ha₂ : ∀ i (x : (Monomialization.productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i)
    {t : Fin n} {J : Ω ≃ₐ[k] Ω}
    (hJ : ∀ (y : (Monomialization.productChart R.C₁ a).ring) (f' : chartHenselSubring R.C₂ a),
      (f' : Ω) = (FF t).flow true y →
        extendToHensel π f' = J (restrictChartPt π (R.h₂ true).dom.ring_le y))
    (Qa : adjoinTuple (adjoinTuple K ![P.u]) a →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![P.u]) (g : adjoinTuple (adjoinTuple K ![P.u]) a),
      (f : Ω) = g → Qa g = P.Q f)
    (hQa : ∀ i (g : adjoinTuple (adjoinTuple K ![P.u]) a), (g : Ω) = a i → Qa g = a i)
    (f : K) (h : adjoinTuple (adjoinTuple K ![P.u]) a) (hfh : (FF t).g (f : Ω) = (h : Ω)) :
    J (P.QK f) = Qa h := by
  have hC := R.mono.2.1.toIsRegularLocalChart
  have hC₁ := R.mono.1.toIsRegularLocalChart
  have hπ' := (hπ.existsUnique_extend_chartHensel hC ha fun i => (ha.absVal_eq i).le).exists
  -- `h` lies in the henselization of `K(a)` and in `K(a)(u)`, so in `K(a)`.
  have hH : (FF t).g (f : Ω) ∈ (FF t).g '' henselization (adjoinTuple K a) :=
    Set.mem_image_of_mem _ <| by
      rw [← coe_henselizationField]
      exact le_henselizationField_adjoinTuple K a f.2
  rw [(FF t).image_henselization, ← coe_henselizationField, hfh] at hH
  obtain ⟨u', hu', v', hv', hv0, hh⟩ := Monomialization.exists_div_of_mem_adjoin
    (adjoinTuple_le_adjoin_model hC.model a (mem_of_mem_adjoinTuple_of_isGaussTuple
      (le_henselizationField _) hP.isGaussTuple_u_henselization_base hP.r_pos
      ((Configuration.adjoinTuple_adjoinTuple_comm K ![P.u] a).le h.2) hH))
  -- The model `D` lies in `K(u)(a)` and in the ring of the product chart, and `Q' = π` on `D`.
  have hDE : Algebra.adjoin k ((R.C₂.model : Set Ω) ∪ Set.range a) ≤
      (adjoinTuple (adjoinTuple K ![P.u]) a).toSubalgebra :=
    Algebra.adjoin_le (Set.union_subset
      (fun x hx => le_adjoinTuple _ a (le_adjoinTuple K ![P.u] (hC.model.2.1 hx)))
      (Set.range_subset_iff.2 (mem_adjoinTuple _ a)))
  have hDR : ∀ {x}, x ∈ Algebra.adjoin k ((R.C₂.model : Set Ω) ∪ Set.range a) →
      x ∈ (Monomialization.productChart R.C₂ a).ring := fun hx =>
    Monomialization.mem_localRing_of_mem hx
  have hL3 : ∀ x ∈ Algebra.adjoin k ((R.C₂.model : Set Ω) ∪ Set.range a),
      ∀ (hxE : x ∈ adjoinTuple (adjoinTuple K ![P.u]) a)
        (hxR : x ∈ (Monomialization.productChart R.C₂ a).ring), Qa ⟨x, hxE⟩ = π ⟨x, hxR⟩ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro hxE hxR
      rcases hx with hx | ⟨i, rfl⟩
      · exact (hQ (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) ⟨x, hC.model.2.1 hx⟩)
          ⟨x, hxE⟩ rfl).trans (hK ⟨⟨x, hC.model.2.1 hx⟩,
            mem_chartSub.2 (Monomialization.mem_localRing_of_mem hx)⟩).symm
      · exact (hQa i ⟨_, hxE⟩ rfl).trans (ha₂ i ⟨_, hxR⟩ rfl).symm
    | algebraMap c => exact fun _ _ => (Qa.commutes c).trans (π.commutes c).symm
    | add x y hx hy ihx ihy =>
      exact fun _ _ => (map_add Qa ⟨x, hDE hx⟩ ⟨y, hDE hy⟩).trans
        ((congrArg₂ (· + ·) (ihx (hDE hx) (hDR hx)) (ihy (hDE hy) (hDR hy))).trans
          (map_add π ⟨x, hDR hx⟩ ⟨y, hDR hy⟩).symm)
    | mul x y hx hy ihx ihy =>
      exact fun _ _ => (map_mul Qa ⟨x, hDE hx⟩ ⟨y, hDE hy⟩).trans
        ((congrArg₂ (· * ·) (ihx (hDE hx) (hDR hx)) (ihy (hDE hy) (hDR hy))).trans
          (map_mul π ⟨x, hDR hx⟩ ⟨y, hDR hy⟩).symm)
  have hπD : ∀ x (hx : x ∈ Algebra.adjoin k ((R.C₂.model : Set Ω) ∪ Set.range a)),
      extendToHensel π (inclHens R.C₂ a ⟨x, hDR hx⟩) = Qa ⟨x, hDE hx⟩ := fun x hx =>
    ((extendToHensel_spec hπ').2 _).trans (hL3 x hx _ _).symm
  -- `f = b / s` on `C₁`, and `Q̂` at the flow images is `J ∘ Q`.
  obtain ⟨b, hb, s, hs, hs0, hf⟩ := hC₁.model.2.2.1 _ f.2
  obtain ⟨cb, rfl⟩ : ∃ c : chartSub K R.C₁, ((c : K) : Ω) = b :=
    ⟨⟨⟨b, hC₁.model.2.1 hb⟩, mem_chartSub.2 (Monomialization.mem_localRing_of_mem hb)⟩, rfl⟩
  obtain ⟨cs, rfl⟩ : ∃ c : chartSub K R.C₁, ((c : K) : Ω) = s :=
    ⟨⟨⟨s, hC₁.model.2.1 hs⟩, mem_chartSub.2 (Monomialization.mem_localRing_of_mem hs)⟩, rfl⟩
  let G : chartSub K R.C₁ → chartHenselSubring R.C₂ a := fun c =>
    ⟨_, flow_mem_chartHenselSubring (FF t) true (R.g_mem t true) (chartPtIncl K R.C₁ a c).2⟩
  have hG : ∀ c, extendToHensel π (G c) = J (P.QK c) := fun c =>
    (hJ (chartPtIncl K R.C₁ a c) (G c) rfl).trans
      (congrArg J (restrictChartPt_chartPtIncl_eq hK c))
  -- `u' g(s) = g(b) v'` in `H(C₂, a)`; apply `Q̂`.
  have hid : u' * (FF t).g ((cs : K) : Ω) = (FF t).g ((cb : K) : Ω) * v' :=
    (div_eq_div_iff hv0 ((map_ne_zero _).2 hs0)).1 (by rw [← hh, ← hfh, hf, map_div₀])
  have hmul : inclHens R.C₂ a ⟨u', hDR hu'⟩ * G cs = G cb * inclHens R.C₂ a ⟨v', hDR hv'⟩ :=
    Subtype.ext hid
  have e := congrArg (extendToHensel π) hmul
  rw [map_mul, map_mul, hπD u' hu', hπD v' hv', hG, hG] at e
  -- Divide.
  have e₁ : f = (cb : K) / cs := Subtype.ext (hf.trans (IntermediateField.coe_div _ _).symm)
  have e₂ : h = ⟨u', hDE hu'⟩ / ⟨v', hDE hv'⟩ :=
    Subtype.ext (hh.trans (IntermediateField.coe_div _ _).symm)
  rw [e₁, e₂, map_div₀, map_div₀, map_div₀]
  refine (div_eq_div_iff ((map_ne_zero _).2 ((map_ne_zero _).2 fun h0 => hs0 ?_))
    ((map_ne_zero _).2 fun h0 => hv0 (congrArg Subtype.val h0))).2 e.symm
  exact congrArg Subtype.val h0

/-- **The pushed families.** On a push over a configuration in a large model, let `π` be a centred
point of the product chart of `C₂` that is `Q` on the ring of `C₂` in `K` and fixes `a`. Then there
are pushed families `g₁` with the conditions `g₁_iso`, `g₁_fix` and `g₁_Q` of a push, and
`g₁ t = Q̂ ∘ g_t` on the ring of `C₁` in `K`. -/
theorem exists_pushedFamilies [IsAlgClosed κ] [Fact p.Prime] [CharP k p]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (h1 : Cardinal.mk k < Algebra.trdeg k κ)
    (hLM : HasLM K) (hKfg : K.FG) (ha : IsGaussTuple K a fun _ => 1) {π : ChartPt R.C₂ a}
    (hπ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π)
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (ha₂ : ∀ i (x : (Monomialization.productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i) :
    ∃ g₁ : Fin n → Ω ≃+* Ω, (∀ t, IsIsometric (g₁ t) ∧ FixesGround k (g₁ t)) ∧
      (∀ t, (∀ i, g₁ t (Fin.append a P.c i) = Fin.append a P.c i) ∧ g₁ t P.u = P.u) ∧
      (∀ Qa : adjoinTuple (adjoinTuple K ![P.u]) a →ₐ[k] Ω,
        (∀ (f : adjoinTuple K ![P.u]) (x : adjoinTuple (adjoinTuple K ![P.u]) a),
          (f : Ω) = x → Qa x = P.Q f) →
        (∀ i (x : adjoinTuple (adjoinTuple K ![P.u]) a), (x : Ω) = a i → Qa x = a i) →
        ∀ t (f : K) (h : adjoinTuple (adjoinTuple K ![P.u]) a),
          (FF t).g (f : Ω) = (h : Ω) → g₁ t (P.QK f) = Qa h) ∧
      ∀ t (f : chartSub K R.C₁) (f' : chartHenselSubring R.C₂ a),
        (f' : Ω) = (FF t).flow true ((f : K) : Ω) → g₁ t (P.QK f) = extendToHensel π f' := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  choose J hJabs hJ using hP.exists_extendToHensel_flow_eq hLM (isLarge_model (p := p) h0 h1)
    ha (trdeg_adjoinTuple_le_aleph0 (Monomialization.trdeg_lt_aleph0_of_fg hKfg).le a) hπ hK ha₂
  have hJF := fun t => flow_conj_mem_henselization ha hπ hK ha₂ (hJ t)
  choose g hg hgτ hgb using fun t => exists_isIsometric_fix_of_isGaussTuple (p := p) h0 h1
    (P.trdeg_adjoinTuple_field_le hKfg)
    (τ := ((J t : Ω →ₐ[k] Ω).comp (adjoinTuple P.field a).val : adjoinTuple P.field a →+* Ω))
    (fun x => hJabs t x) (fun x => henselizationField_le_algHull _ ((hJF t).2 _ x.2))
    (hP.isGaussTuple_uc ha) (by rintro (i | i); exacts [hP.r_pos, one_pos])
  have hgJ : ∀ t (f : K), g t (P.QK f) = J t (P.QK f) := fun t f => hgτ t
    ⟨_, le_adjoinTuple P.field a (show P.QK f ∈ P.field from AlgHom.mem_fieldRange.2 ⟨f, rfl⟩)⟩
  refine ⟨g, fun t => ⟨hg t, fun c => (hgτ t ⟨_, IntermediateField.algebraMap_mem _ c⟩).trans
    ((J t).commutes c)⟩, fun t => ⟨fun i => ?_, hgb t (Sum.inl 0)⟩,
    fun Qa hQ hQa t f h hfh => (hgJ t f).trans
      (hP.flow_conj_eq_of_algHom ha hπ hK ha₂ (hJ t) Qa hQ hQa f h hfh), fun t f f' hf' =>
    (hgJ t f).trans ((congrArg (J t) (restrictChartPt_chartPtIncl_eq hK f)).symm.trans
      (hJ t (chartPtIncl K R.C₁ a f) f' hf').symm)⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    exact (hgτ t ⟨_, mem_adjoinTuple P.field a i⟩).trans ((hJF t).1 i)
  · rw [Fin.append_right]
    exact hgb t (Sum.inr i)

end IsPushCoreView

end PushView

end Descent

end Singularity.Charts
