/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.TwistWordHensel
import Singularity.Charts.Tower.MovedPt
import Singularity.Charts.Tower.PushMoves

/-!
# The twist word at the inclusion

Read at the inclusion of `H(D₄, a)`, each stage of a twist word is a known point: the first
flow stage is `Φ`, the inner Θ stage is the extension of the move to `Q₃`, and the second flow
stage is `Q₃`. So the word is the action `Θi(Q₃, s')`. The top points, the extensions to
`H(D₄, a)` of points of the product chart ring, start the words of
`Letter.exists_isHenselFun_eq_twistWordFun`.

## Main results

* `Tower.twistWord_subtype_eq_act`: the twist word at the inclusion is `Θi(Q₃, s')`.
* `Tower.isHenselFamily_topPt`, `Tower.topPt_subtype`: the top points form a Henselian family,
  and the top point of the inclusion is the inclusion of `H(D₄, a)`.

The proofs use `Tower.thetaStage_spec`, `Charts.eqOn_henselization_adjoinTuple`,
`Charts.ringHom_ext_hensClosure`, `HenselFun.hensExt_eq` and
`HenselFun.IsHenselFamily.comp_hensExt`.

This is part of item B4.5c of route R1 for Statement C (issue #1435).
-/

universe u

namespace Singularity.Charts.Tower

open HenselFun Letter Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {D₀ D₁ D₂ D₃ D₄ : Chart k κ} {N e : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

/-- **The twist word at the inclusion.** Read at the inclusion of `H(D₄, a)`, with the inputs
`ν₁ s₀` and `ν₃ s'`, the twist word of the flows of `Φ` and the lifts `T₁` of `Θ` and `T₃` of
`Θi` is the action `Θi(Q₃, s')`, where `Φ` moves the inclusion of `K` to `Q₁` and moves
`Θ(Q₁, s₀)` back to `Q₃`. -/
theorem twistWord_subtype_eq_act (hC₀ : IsRegularLocalChart K D₀)
    (hC₁ : IsRegularLocalChart K D₁) (hC₂ : IsRegularLocalChart K D₂)
    (hC₃ : IsRegularLocalChart K D₃)
    (ha : IsGaussTuple K a fun _ => 1) (Φ : Bridge.IsometricFamily K a)
    (hGt : ∀ x ∈ chartHenselSubring D₃ a, Φ.flow true x ∈ chartHenselSubring D₄ a)
    (hGf : ∀ x ∈ chartHenselSubring D₁ a, Φ.flow false x ∈ chartHenselSubring D₂ a)
    {Θ Θi : HenselianPointAction K e} {ν₁ : chartSub K D₃} {ν₃ : chartSub K D₁}
    {T₁ : (MvPolynomial (Fin e) (chartSub K D₃) →+* Ω) → chartSub K D₂ →+* Ω}
    {T₃ : (MvPolynomial (Fin e) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω}
    (h₁ : IsActionLift K Θ D₂ D₃ ν₁ T₁) (h₃ : IsActionLift K Θi D₀ D₁ ν₃ T₃)
    (h₁₂ : D₁.ring ≤ D₂.ring) (h₁₃ : D₁.ring ≤ D₃.ring)
    (y : (MvPolynomial (Fin e) (chartSub K D₃) →+* Ω) → Ω)
    (hy : ∀ Q, IsAdmissiblePoint (ballCIdeal (chartSub K D₃) e) Q →
      T₁ Q (chartSubIncl K h₁₂ ν₃) = Q (MvPolynomial.C (chartSubIncl K h₁₃ ν₃)) * y Q)
    (ut₁ ut₃ : chartHenselSubring D₄ a) (uf : chartHenselSubring D₂ a)
    (hut₁ : (ut₁ : Ω) * ((ν₁ : K) : Ω) = Φ.flow true ((ν₁ : K) : Ω))
    (hut₃ : (ut₃ : Ω) * ((ν₃ : K) : Ω) = Φ.flow true ((ν₃ : K) : Ω))
    (huf : (uf : Ω) * ((ν₃ : K) : Ω) = Φ.flow false ((ν₃ : K) : Ω))
    {s₀ s' : Fin e → Ω} (hs₀ : ∀ i, absVal (s₀ i) ≤ 1) (hs' : ∀ i, absVal (s' i) ≤ 1)
    {Q₁ Q₃ : K →ₐ[k] Ω} (hQ₁ : Φ.Moves true a (IntermediateField.val K) Q₁)
    (hQ₃ : Φ.Moves false a (Θ.act Q₁ s₀) Q₃) (ξ : chartSub K D₀) :
    twistWord (fun _ hf => hC₀.model.localRing_subset hf)
      (fun _ hf => hC₂.model.localRing_subset hf) ha (Φ.flow true) hGt T₁ (Φ.flow false) hGf
      T₃ y ut₁ ut₃ uf (chartHenselSubring D₄ a).subtype (fun l => ((ν₁ : K) : Ω) * s₀ l)
      (fun l => ((ν₃ : K) : Ω) * s' l) (chartSubToHensel K D₀ a ξ) = Θi.act Q₃ s' (ξ : K) := by
  have ha1 : ∀ i, absVal (a i) ≤ 1 := fun i => (ha.absVal_eq i).le
  have hQ₁p : ∀ f : K, absVal (Q₁ f) = absVal (f : Ω) := hQ₁.isPt
  have hQ₃pt := hQ₃.isPt
  have hQ₃p : ∀ f : K, absVal (Q₃ f) = absVal (f : Ω) := hQ₃pt
  have h1 : ∀ f : K, Q₁ f = Φ.flow true (f : Ω) := fun f => by
    obtain ⟨j₁, hj₁, hj₁K, hj₁a, hQ⟩ := hQ₁
    rw [show Q₁ f = j₁ (Φ.flow true f) by simpa only [Charts.ofAmbient_coe] using hQ f f.2]
    refine eqOn_henselization_adjoinTuple (L := K) (a := a) (j' := RingEquiv.refl Ω) hj₁
      (fun _ => rfl) (fun g => ?_) hj₁a _ ((Φ.isLetter_flow true).2 f)
    exact (show j₁ (g : Ω) = K.val g by simpa only [Charts.ofAmbient_coe] using hj₁K g g.2)
  set S1 := flowStage (Φ.flow true) hGt (chartHenselSubring D₄ a).subtype
  set x₁ : Fin e → Ω := fun l => (chartHenselSubring D₄ a).subtype ut₁ * (((ν₁ : K) : Ω) * s₀ l)
  have hS1 : IsLocalContraction S1 :=
    IsLocalContraction.of_isometric (hC₃.chartHenselSubring_le_integer ha1) fun x =>
      Φ.isIsometric_flow true x
  have e₁ : ∀ l, x₁ l = Q₁ (ν₁ : K) * s₀ l := fun l => by
    show (ut₁ : Ω) * (((ν₁ : K) : Ω) * s₀ l) = _
    rw [← mul_assoc, hut₁, h1]
  have hx₁ : ∀ l, absVal (x₁ l) ≤ 1 := fun l => by
    rw [e₁, Valuation.map_mul, hQ₁p]
    exact mul_le_one' (absVal_le_one_of_mem_chartSub hC₃ ν₁) (hs₀ l)
  obtain ⟨hL2, hT2, ha2⟩ := thetaStage_spec hC₂ hC₃ ha h₁ hS1 hx₁
  set S2 := thetaStage (fun _ hf => hC₂.model.localRing_subset hf) ha T₁ S1 x₁
  set P₁ := extendPt (S1.comp (chartSubToHensel K D₃ a)) x₁
  have hP : P₁ = extendPt (restrictPt Q₁ D₃) fun l => Q₁ (ν₁ : K) * s₀ l :=
    congrArg₂ (fun (π : chartSub K D₃ →+* Ω) (x : Fin e → Ω) => extendPt π x)
      (RingHom.ext fun f => (h1 f).symm) (funext e₁)
  have hact₁ : ∀ f : chartSub K D₂, T₁ P₁ f = Θ.act Q₁ s₀ (f : K) := fun f => by
    rw [hP]
    exact h₁.act Q₁ s₀ hQ₁.isPt hs₀ f
  obtain ⟨j₂, hj₂, hj₂K, hj₂a, hQ₃'⟩ := hQ₃
  have hj₂f : ∀ f : K, j₂ f = Θ.act Q₁ s₀ f := fun f => by
    simpa only [Charts.ofAmbient_coe] using hj₂K f f.2
  have hQ₃f : ∀ f : K, Q₃ f = j₂ (Φ.flow false f) := fun f => by
    simpa only [Charts.ofAmbient_coe] using hQ₃' f f.2
  have hS2 : S2 = (j₂ : Ω →+* Ω).comp (chartHenselSubring D₂ a).subtype := by
    refine ringHom_ext_hensClosure hL2 (IsLocalContraction.of_isometric
      (hC₂.chartHenselSubring_le_integer ha1) fun x => hj₂ x) fun x hx => ?_
    have hE : Subring.closure ((D₂.ring : Set Ω) ∪ Set.range a) ≤
        (S2.eqLocus ((j₂ : Ω →+* Ω).comp (chartHenselSubring D₂ a).subtype)).map
          (chartHenselSubring D₂ a).subtype := by
      refine Subring.closure_le.2 (Set.union_subset (fun f hf => ?_) ?_)
      · lift f to K using hC₂.model.localRing_subset hf
        exact Subring.mem_map.2 ⟨⟨f, mem_chartHenselSubring_of_mem_ring hf⟩,
          (hT2 ⟨f, hf⟩).trans ((hact₁ ⟨f, hf⟩).trans (hj₂f f).symm), rfl⟩
      · rintro _ ⟨i, rfl⟩
        exact Subring.mem_map.2 ⟨⟨a i, mem_chartHenselSubring_apply i⟩,
          (ha2 i).trans ((Φ.map_param i).trans (hj₂a i).symm), rfl⟩
    obtain ⟨z, hz, rfl⟩ := Subring.mem_map.1 (hE hx)
    exact hz
  set S3 := flowStage (Φ.flow false) hGf S2
  have hS3 : ∀ x : chartHenselSubring D₁ a, S3 x = j₂ (Φ.flow false x) := fun x =>
    RingHom.congr_fun hS2 ⟨Φ.flow false x, hGf x x.2⟩
  have hL3 : IsLocalContraction S3 :=
    IsLocalContraction.of_isometric (hC₁.chartHenselSubring_le_integer ha1) fun x => by
      rw [hS3, hj₂, Φ.isIsometric_flow false]
  have hadm := isAdmissiblePoint_extendPt_chartSubToHensel (K := K)
    (hC₃.chartHenselSubring_le_integer ha1) hS1 hx₁
  have hPC : P₁ (MvPolynomial.C (chartSubIncl K h₁₃ ν₃)) = (ut₃ : Ω) * ((ν₃ : K) : Ω) :=
    (MvPolynomial.eval₂Hom_C _ _ _).trans hut₃.symm
  have hν₃ : j₂ ((ν₃ : K) : Ω) = (ut₃ : Ω) * ((ν₃ : K) : Ω) * y P₁ := by
    rw [hj₂f, ← hPC, ← hy P₁ hadm]
    exact (hact₁ (chartSubIncl K h₁₂ ν₃)).symm
  have hj₂uf : j₂ (uf : Ω) = S2 uf := (RingHom.congr_fun hS2 uf).symm
  have hQν : Q₃ (ν₃ : K) = (ut₃ : Ω) * y P₁ * S2 uf * ((ν₃ : K) : Ω) := by
    rw [hQ₃f, ← huf, map_mul, hν₃, hj₂uf]
    ring
  set x₃ : Fin e → Ω := fun l =>
    (chartHenselSubring D₄ a).subtype ut₃ * y P₁ * S2 uf * (((ν₃ : K) : Ω) * s' l)
  have e₃ : ∀ l, x₃ l = Q₃ (ν₃ : K) * s' l := fun l => by
    rw [hQν]
    show (ut₃ : Ω) * y P₁ * S2 uf * (((ν₃ : K) : Ω) * s' l) = _
    ring
  have hx₃ : ∀ l, absVal (x₃ l) ≤ 1 := fun l => by
    rw [e₃, Valuation.map_mul, hQ₃p]
    exact mul_le_one' (absVal_le_one_of_mem_chartSub hC₁ ν₃) (hs' l)
  obtain ⟨-, hT4, -⟩ := thetaStage_spec hC₀ hC₁ ha h₃ hL3 hx₃
  have hP3 : extendPt (S3.comp (chartSubToHensel K D₁ a)) x₃ =
      extendPt (restrictPt Q₃ D₁) fun l => Q₃ (ν₃ : K) * s' l :=
    congrArg₂ (fun (π : chartSub K D₁ →+* Ω) (x : Fin e → Ω) => extendPt π x)
      (RingHom.ext fun f => (hS3 _).trans (hQ₃f f).symm) (funext e₃)
  exact (hT4 ξ).trans ((congrArg (fun P => T₃ P ξ) hP3).trans (h₃.act Q₃ s' hQ₃pt hs' ξ))

/-! ### The top point -/

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- The **top point** of a point `ω` of the ring of the product chart of `D₄` and `a`, read in
`L`: the extension of `ω` to `H(D₄, a)`. -/
noncomputable def topPt (hDL : ∀ x ∈ (productChart D₄ a).ring.toSubring, x ∈ L)
    (ω : chartSub L (productChart D₄ a) →+* HahnSeries ℝ κ) :
    chartHenselSubring D₄ a →+* HahnSeries ℝ κ :=
  hensExt (fun _ hx => chartBaseRing_le_chartHenselSubring hx) (ω.comp (ringToChartSub hDL))

/-- **The top points of a Henselian family** are a Henselian family, for the small elements of
the ring of the product chart and the open unit ball of `H(D₄, a)`. -/
theorem isHenselFamily_topPt (hC₄ : IsRegularLocalChart K D₄) (ha : IsGaussTuple K a fun _ => 1)
    (hDL : ∀ x ∈ (productChart D₄ a).ring.toSubring, x ∈ L) {A : Type u} [CommRing A]
    {I : Ideal A} {β : (A →+* Ω) → chartSub L (productChart D₄ a) →+* Ω}
    {τβ : chartSub L (productChart D₄ a) →+* A ⧸ I}
    (hβ : IsHenselFamily I (smallIdeal (chartSub L (productChart D₄ a))) β τβ) :
    ∃ τ, IsHenselFamily I
      (ballIdeal (hC₄.chartHenselSubring_le_integer fun i => (ha.absVal_eq i).le))
      (fun π => topPt hDL (β π)) τ := by
  have ha1 : ∀ i, absVal (a i) ≤ 1 := fun i => (ha.absVal_eq i).le
  have hD : (productChart D₄ a).ring.toSubring ≤ Valuation.integer (absVal (κ := κ)) :=
    hC₄.chartBaseRing_le_integer ha1
  have : IsIntegrallyClosed (productChart D₄ a).ring.toSubring :=
    hC₄.isIntegrallyClosed_chartBaseRing ha ha1
  exact ⟨_, IsHenselFamily.comp_hensExt
    (Subring.closure_le.2 ring_union_range_subset_chartBaseRing)
    (fun _ hx => chartBaseRing_le_chartHenselSubring hx) hD
    (fun _ hy h1 => inv_mem_localRing (A := (productChart D₄ a).model) hy h1)
    (hβ.comp (IsHenselFamily.ofRingHom (κ := κ) (ringToChartSub hDL) (J := ballIdeal hD)
      fun y hy => Ideal.mem_comap.2 (Ideal.subset_span
        (s := {r : chartSub L (productChart D₄ a) | absVal ((r : L) : Ω) < 1}) hy)))⟩

/-- **The top point of the inclusion** is the inclusion of `H(D₄, a)`. -/
theorem topPt_subtype (hC₄ : IsRegularLocalChart K D₄) (ha : IsGaussTuple K a fun _ => 1)
    (hDL : ∀ x ∈ (productChart D₄ a).ring.toSubring, x ∈ L) :
    topPt hDL ((algebraMap L Ω).comp (chartSub L (productChart D₄ a)).subtype) =
      (chartHenselSubring D₄ a).subtype :=
  hensExt_eq (Subring.closure_le.2 ring_union_range_subset_chartBaseRing) _
    (IsLocalContraction.of_isometric
      (hC₄.chartHenselSubring_le_integer fun i => (ha.absVal_eq i).le) fun _ => rfl)
    fun _ => rfl

end Singularity.Charts.Tower
