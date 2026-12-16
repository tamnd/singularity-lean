/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ThetaStage
import Singularity.Charts.Tower.OverChartBase
import Singularity.Charts.Letter.TwistMonic

/-!
# Twist words are Henselian

A twist word reads a point `β` of `H(D₄, a)` down a chain of charts `D₄, D₃, D₂, D₁, D₀`: a flow
stage through `G_t`, an inner Θ stage through the lift `T₁`, a flow stage through `G_f` and an
outer Θ stage through the lift `T₃`. The inner input is `β(u_t1) · x₁`. The outer input is
`U · x₃`, where the unit factor `U` is the product of `β(u_t3)`, of a Henselian function `y` at
the input point of `T₁`, and of the inner stage at `u_f`. This file shows that a Henselian family
`β` and Henselian inputs give a Henselian family of words, and reads the word on the twist
quotient.

## Main definitions

* `Letter.twistWord`: the twist word at a point of `H(D₄, a)` and two inputs.
* `Letter.twistWordFun`: the word function over `R₀` at a base point and a point, minus a constant.

## Main results

* `Tower.IsActionLift.restrictSource`: a lift from `C` to `C'` restricts to a lift from a chart
  dominated by `C`.
* `Letter.isHenselFamily_twistWord`: the twist words of a Henselian family are a Henselian family.
* `Letter.exists_isHenselFun_twistWord`: on the twist quotient over `R`, the word at a top family
  minus a constant is Henselian.
* `Letter.exists_isHenselFun_eq_twistWordFun`: a Henselian function on the twist quotient that is
  `twistQuotWord` of the word function, wherever `χ(ν) ≠ 0`.

This is part of item B4.5c of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Restricting the source of a lift.** A lift `T` from `C` to `C'` restricts to a lift from
every chart `C₀` that `C` dominates, for regular local charts. -/
theorem IsActionLift.restrictSource {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {ℓ : Letter.HenselianPointAction K e} {C₀ C C' : Chart k κ} {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h : IsActionLift K ℓ C C' ν T) (hC₀ : IsRegularLocalChart K C₀)
    (hC : IsRegularLocalChart K C) (hC' : IsRegularLocalChart K C') (hd : C.Dominates C₀) :
    IsActionLift K ℓ C₀ C' ν fun π => (T π).comp (chartSubIncl K hd.ring_le) where
  dom := h.dom.trans hd hC'.z_ne_zero
  mono := h.mono
  hens f := h.hens (chartSubIncl K hd.ring_le f)
  const c π hπ := h.const c π hπ
  unit := fun _ hm => h.unit _ (hd.isMonomial hC₀ hC hm)
  act := fun P s hP hs _ => h.act P s hP hs _

end Singularity.Charts.Tower

namespace Singularity.Charts.Letter

open HenselFun Monomialization Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {D₀ D₁ D₂ D₃ D₄ : Chart k κ} {N e : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

section Word

variable (hD₀ : ∀ x ∈ D₀.ring.toSubring, x ∈ K) (hD₂ : ∀ x ∈ D₂.ring.toSubring, x ∈ K)
  (ha : IsGaussTuple K a fun _ => 1) (Gt : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
  (hGt : ∀ x ∈ chartHenselSubring D₃ a, Gt x ∈ chartHenselSubring D₄ a)
  (T₁ : (MvPolynomial (Fin e) (chartSub K D₃) →+* HahnSeries ℝ κ) →
    chartSub K D₂ →+* HahnSeries ℝ κ) (Gf : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
  (hGf : ∀ x ∈ chartHenselSubring D₁ a, Gf x ∈ chartHenselSubring D₂ a)
  (T₃ : (MvPolynomial (Fin e) (chartSub K D₁) →+* HahnSeries ℝ κ) →
    chartSub K D₀ →+* HahnSeries ℝ κ)
  (y : (MvPolynomial (Fin e) (chartSub K D₃) →+* HahnSeries ℝ κ) → HahnSeries ℝ κ)
  (ut₁ ut₃ : chartHenselSubring D₄ a) (uf : chartHenselSubring D₂ a)

/-- The **twist word** at a point `β` of `H(D₄, a)` and inputs `x₁`, `x₃`: the flow stage through
`G_t`, the Θ stage of `T₁` at the input `β(u_t1) · x₁`, the flow stage through `G_f`, and the Θ
stage of `T₃` at the input `U · x₃`. The unit factor `U` is `β(u_t3)` times `y` at the input point
of `T₁` times the inner stage at `u_f`. -/
noncomputable def twistWord (β : chartHenselSubring D₄ a →+* HahnSeries ℝ κ)
    (x₁ x₃ : Fin e → HahnSeries ℝ κ) : chartHenselSubring D₀ a →+* HahnSeries ℝ κ :=
  thetaStage hD₀ ha T₃ (flowStage Gf hGf (thetaStage hD₂ ha T₁ (flowStage Gt hGt β)
      fun l => β ut₁ * x₁ l)) fun l =>
    β ut₃ * y (extendPt ((flowStage Gt hGt β).comp (chartSubToHensel K D₃ a))
      fun l => β ut₁ * x₁ l) *
      thetaStage hD₂ ha T₁ (flowStage Gt hGt β) (fun l => β ut₁ * x₁ l) uf * x₃ l

/-- The **word function** over `R₀`: the twist word at the top point `top₀ π` of a point `π` of
`R₀`, with the inputs `π(ν₁) · z ∘ inl` and `π(ν₃) · z ∘ inr`, at `ξ`, minus `π ξ₀`. -/
noncomputable def twistWordFun {R₀ : Type u} [CommRing R₀]
    (top₀ : (R₀ →+* HahnSeries ℝ κ) → chartHenselSubring D₄ a →+* HahnSeries ℝ κ)
    (ν₁ ν₃ ξ₀ : R₀) (ξ : chartHenselSubring D₀ a) (π : R₀ →+* HahnSeries ℝ κ)
    (z : Fin e ⊕ Fin e → HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  twistWord hD₀ hD₂ ha Gt hGt T₁ Gf hGf T₃ y ut₁ ut₃ uf
    (top₀ π) (fun l => π ν₁ * z (Sum.inl l))
    (fun l => π ν₃ * z (Sum.inr l)) ξ - π ξ₀

variable {Gt T₁ Gf T₃ y}

/-- **The twist words of a Henselian family** are a Henselian family. Let `T₁` lift a point
action from the regular local chart `D₂` to `D₃` and `T₃` from the regular local chart `D₀` to
`D₁`, let `G_t` and `G_f` be isometric and `y` Henselian. A Henselian family `β` of points of
`H(D₄, a)` and Henselian inputs give the Henselian family of words, for the open unit balls. -/
theorem isHenselFamily_twistWord (hC₀ : IsRegularLocalChart K D₀)
    (hC₂ : IsRegularLocalChart K D₂) {ℓ₁ ℓ₃ : HenselianPointAction K e} {ν₁ : chartSub K D₃}
    {ν₃ : chartSub K D₁} (h₁ : IsActionLift K ℓ₁ D₂ D₃ ν₁ T₁)
    (h₃ : IsActionLift K ℓ₃ D₀ D₁ ν₃ T₃) (hGti : IsIsometric Gt) (hGfi : IsIsometric Gf)
    {y₀ : MvPolynomial (Fin e) (chartSub K D₃)}
    (hy : IsHenselFun (ballCIdeal (chartSub K D₃) e) y y₀) {A : Type u} [CommRing A]
    {I : Ideal A} {hQ₄ : chartHenselSubring D₄ a ≤ Valuation.integer (absVal (κ := κ))}
    {β : (A →+* HahnSeries ℝ κ) → chartHenselSubring D₄ a →+* HahnSeries ℝ κ}
    {τβ : chartHenselSubring D₄ a →+* A ⧸ I} (hβ : IsHenselFamily I (ballIdeal hQ₄) β τβ)
    (x₁ x₃ : (A →+* HahnSeries ℝ κ) → Fin e → HahnSeries ℝ κ) (x₁₀ x₃₀ : Fin e → A)
    (hx₁ : ∀ l, IsHenselFun I (fun π => x₁ π l) (x₁₀ l))
    (hx₃ : ∀ l, IsHenselFun I (fun π => x₃ π l) (x₃₀ l)) :
    ∃ τ, IsHenselFamily I
      (ballIdeal (hC₀.chartHenselSubring_le_integer fun i => (ha.absVal_eq i).le))
      (fun π => twistWord hD₀ hD₂ ha Gt hGt T₁ Gf hGf T₃ y ut₁ ut₃ uf (β π) (x₁ π) (x₃ π)) τ := by
  have hQ₃ : chartHenselSubring D₃ a ≤ Valuation.integer (absVal (κ := κ)) := fun x hx => by
    show absVal x ≤ 1
    rw [← hGti x]
    exact hQ₄ (hGt x hx)
  obtain ⟨_, F₃⟩ := isHenselFamily_flowStage (hQ := hQ₃) hGti hGt hβ
  obtain ⟨w₁, hw₁⟩ := hβ.exists_isHenselFun ⟨ut₁, isHenselFun_apply ut₁⟩
  have hX : ∀ l, IsHenselFun I (fun π => β π ut₁ * x₁ π l) (w₁ * x₁₀ l) :=
    fun l => hw₁.mul (hx₁ l)
  obtain ⟨_, F₂⟩ := isHenselFamily_thetaStage hC₂ ha h₁ F₃
    (fun π l => β π ut₁ * x₁ π l) (fun l => w₁ * x₁₀ l) hX
  -- `y` at the input point of `T₁`
  have Fy := (F₃.comp (IsHenselFamily.ofRingHom (κ := κ) (chartSubToHensel K D₃ a)
    (I := ballIdeal hQ₃) (J := smallIdeal (chartSub K D₃))
    (Ideal.span_le.2 fun _ hr => hr))).eval₂Hom (fun π l => β π ut₁ * x₁ π l)
      (fun l => w₁ * x₁₀ l) hX
  rw [← ballCIdeal_eq_map] at Fy
  obtain ⟨wy, hwy⟩ := Fy.exists_isHenselFun ⟨y₀, hy⟩
  obtain ⟨wf, hwf⟩ := F₂.exists_isHenselFun ⟨uf, isHenselFun_apply uf⟩
  obtain ⟨w₃, hw₃⟩ := hβ.exists_isHenselFun ⟨ut₃, isHenselFun_apply ut₃⟩
  have hQ₁ : chartHenselSubring D₁ a ≤ Valuation.integer (absVal (κ := κ)) := fun x hx => by
    show absVal x ≤ 1
    rw [← hGfi x]
    exact hC₂.chartHenselSubring_le_integer (fun i => (ha.absVal_eq i).le) (hGf x hx)
  obtain ⟨_, F₁⟩ := isHenselFamily_flowStage (hQ := hQ₁) hGfi hGf F₂
  exact isHenselFamily_thetaStage hC₀ ha h₃ F₁
    (fun π l => β π ut₃ * y (extendPt ((flowStage Gt hGt (β π)).comp (chartSubToHensel K D₃ a))
      fun l => β π ut₁ * x₁ π l) *
      thetaStage hD₂ ha T₁ (flowStage Gt hGt (β π)) (fun l => β π ut₁ * x₁ π l) uf * x₃ π l)
    (fun l => w₃ * wy * wf * x₃₀ l) fun l => ((hw₃.mul hwy).mul hwf).mul (hx₃ l)

-- The quotient map onto the twist quotient, the small constants of `R[X][Y]` and their image.
set_option hygiene false in
local notation "mkT" => Ideal.Quotient.mk (Ideal.span (Set.range (homTwistPoly p c ν)))
set_option hygiene false in
local notation "J₀" => (ballCIdeal R e).map
  (C : MvPolynomial (Fin e) R →+* MvPolynomial (Fin e) (MvPolynomial (Fin e) R))
set_option hygiene false in
local notation "E₀" => (ballCIdeal R e).map
  (algebraMap (MvPolynomial (Fin e) _) (TwistQuot p c ν))

/-- The quotient map onto the twist quotient gives a Henselian family. -/
private theorem exists_isHenselFamily_mk {L : IntermediateField k (HahnSeries ℝ κ)}
    {R : Subring L} (p : ℕ) {D : ℕ} (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R) :
    ∃ τ, IsHenselFamily (κ := κ) E₀ J₀ (fun π : TwistQuot p c ν →+* HahnSeries ℝ κ => π.comp mkT)
      τ :=
  ⟨_, IsHenselFamily.ofRingHom (κ := κ) (I := E₀) mkT (by
    rw [← Ideal.Quotient.mk_comp_algebraMap, MvPolynomial.algebraMap_eq, ← Ideal.map_map]
    exact Ideal.le_comap_map)⟩

/-- **The twist word on the twist quotient** is Henselian. Over a subring `R` of a subfield of
`Ω`, let `top` be a Henselian family of points of `H(D₄, a)` over `R[X][Y]` for the small
constants. At a point `χ` of `TwistQuot p c ν`, the twist word at `top (χ ∘ mk)` with the inputs
`χ(r₁ X)` and `χ(r₃ Y)`, at `ξ`, minus `χ(ξ₀)`, is Henselian for the small constants. -/
theorem exists_isHenselFun_twistWord (hC₀ : IsRegularLocalChart K D₀)
    (hC₂ : IsRegularLocalChart K D₂) {ℓ₁ ℓ₃ : HenselianPointAction K e} {ν₁ : chartSub K D₃}
    {ν₃ : chartSub K D₁} (h₁ : IsActionLift K ℓ₁ D₂ D₃ ν₁ T₁)
    (h₃ : IsActionLift K ℓ₃ D₀ D₁ ν₃ T₃) (hGti : IsIsometric Gt) (hGfi : IsIsometric Gf)
    {y₀ : MvPolynomial (Fin e) (chartSub K D₃)}
    (hy : IsHenselFun (ballCIdeal (chartSub K D₃) e) y y₀)
    {L : IntermediateField k (HahnSeries ℝ κ)} {R : Subring L} {p D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R)
    {hQ₄ : chartHenselSubring D₄ a ≤ Valuation.integer (absVal (κ := κ))}
    {top : (MvPolynomial (Fin e) (MvPolynomial (Fin e) R) →+* HahnSeries ℝ κ) →
      chartHenselSubring D₄ a →+* HahnSeries ℝ κ}
    {τ} (htop : IsHenselFamily J₀ (ballIdeal hQ₄) top τ)
    (r₁ r₃ ξ₀ : R) (ξ : chartHenselSubring D₀ a) :
    ∃ b, IsHenselFun E₀ (fun χ => twistWord hD₀ hD₂ ha Gt hGt T₁ Gf hGf T₃ y ut₁ ut₃ uf
        (top (χ.comp mkT))
        (fun l => χ (mkT (C (C r₁) * pivVar (Sum.inl l))))
        (fun l => χ (mkT (C (C r₃) * pivVar (Sum.inr l)))) ξ -
          χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C ξ₀))) b := by
  obtain ⟨_, Fq⟩ := exists_isHenselFamily_mk (κ := κ) p c ν
  obtain ⟨_, F⟩ := isHenselFamily_twistWord hD₀ hD₂ ha hGt hGf ut₁ ut₃ uf hC₀ hC₂ h₁ h₃ hGti hGfi
    hy (Fq.comp htop)
    (fun (χ : TwistQuot p c ν →+* HahnSeries ℝ κ) l => χ (mkT (C (C r₁) * pivVar (Sum.inl l))))
    (fun (χ : TwistQuot p c ν →+* HahnSeries ℝ κ) l => χ (mkT (C (C r₃) * pivVar (Sum.inr l))))
    _ _ (fun l => isHenselFun_apply _) fun l => isHenselFun_apply _
  obtain ⟨b, hb⟩ := F.exists_isHenselFun ⟨ξ, isHenselFun_apply ξ⟩
  exact ⟨_, (hb.add (isHenselFun_apply
    (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C ξ₀))).neg).congr
      fun χ _ => sub_eq_add_neg _ _⟩

/-- **The word function on the twist quotient.** Let `f : R₀ → R`, let `ν` scale the twist
quotient over `R`, and let `r_m ν = f ν_m`. Let `top₀` send points of `R₀` to points of
`H(D₄, a)`, such that `ω ↦ top₀ (ω ∘ C ∘ C ∘ f)` is a Henselian family over `R[X][Y]` for the
small constants. Then a Henselian function on `TwistQuot p c ν` is the word function
read by `twistQuotWord`, at `χ ∘ f` and the variables of `χ` divided by `χ(ν)`, wherever
`χ(ν) ≠ 0`. It is the word of `exists_isHenselFun_twistWord` where `χ(ν) = 0`. -/
theorem exists_isHenselFun_eq_twistWordFun (hC₀ : IsRegularLocalChart K D₀)
    (hC₂ : IsRegularLocalChart K D₂) {ℓ₁ ℓ₃ : HenselianPointAction K e} {ν₁ : chartSub K D₃}
    {ν₃ : chartSub K D₁} (h₁ : IsActionLift K ℓ₁ D₂ D₃ ν₁ T₁)
    (h₃ : IsActionLift K ℓ₃ D₀ D₁ ν₃ T₃) (hGti : IsIsometric Gt) (hGfi : IsIsometric Gf)
    {y₀ : MvPolynomial (Fin e) (chartSub K D₃)}
    (hy : IsHenselFun (ballCIdeal (chartSub K D₃) e) y y₀)
    {L : IntermediateField k (HahnSeries ℝ κ)} {R : Subring L} {p D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R)
    {hQ₄ : chartHenselSubring D₄ a ≤ Valuation.integer (absVal (κ := κ))}
    {R₀ : Type u} [CommRing R₀] (f : R₀ →+* R)
    (top₀ : (R₀ →+* HahnSeries ℝ κ) → chartHenselSubring D₄ a →+* HahnSeries ℝ κ) {τ}
    (htop : IsHenselFamily J₀ (ballIdeal hQ₄) (fun ω => top₀ ((ω.comp (C.comp C)).comp f)) τ)
    (ν₁' ν₃' ξ₀ : R₀) (r₁ r₃ : R) (hr₁ : r₁ * ν = f ν₁') (hr₃ : r₃ * ν = f ν₃')
    (ξ : chartHenselSubring D₀ a) :
    ∃ g : (TwistQuot p c ν →+* HahnSeries ℝ κ) → HahnSeries ℝ κ,
      (∃ b, IsHenselFun E₀ g b) ∧
      ∀ χ, χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C ν)) ≠ 0 →
        g χ = twistQuotWord p f
          (twistWordFun hD₀ hD₂ ha Gt hGt T₁ Gf hGf T₃ y ut₁ ut₃ uf top₀ ν₁' ν₃' ξ₀ ξ) c ν χ := by
  classical
  obtain ⟨b, hb⟩ := exists_isHenselFun_twistWord hD₀ hD₂ ha hGt hGf ut₁ ut₃ uf hC₀ hC₂ h₁ h₃ hGti
    hGfi hy c ν htop r₁ r₃ (f ξ₀) ξ
  refine ⟨fun χ => if χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C ν)) = 0 then
      twistWord hD₀ hD₂ ha Gt hGt T₁ Gf hGf T₃ y ut₁ ut₃ uf
        (top₀ (((χ.comp mkT).comp (C.comp C)).comp f))
        (fun l => χ (mkT (C (C r₁) * pivVar (Sum.inl l))))
        (fun l => χ (mkT (C (C r₃) * pivVar (Sum.inr l)))) ξ -
          χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C (f ξ₀)))
    else twistQuotWord p f
      (twistWordFun hD₀ hD₂ ha Gt hGt T₁ Gf hGf T₃ y ut₁ ut₃ uf top₀ ν₁' ν₃' ξ₀ ξ) c ν χ,
    ⟨b, hb.congr fun χ _ => ?_⟩, fun χ hν => by simp only [hν, ↓reduceIte]⟩
  by_cases hν : χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C ν)) = 0
  · simp only [hν, ↓reduceIte]
  simp only [hν, ↓reduceIte]
  have halg : ∀ q, algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) q =
      mkT (C q) := fun q => by rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  have hin : ∀ (r : R) (ν₀ : R₀), r * ν = f ν₀ → ∀ j,
      χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C (f ν₀))) *
          (χ (mkT (pivVar j)) / χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C ν))) =
        χ (mkT (C (C r) * pivVar j)) := fun r ν₀ hr j => by
    have h1 : χ (mkT (C (C r) * pivVar j)) =
        χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C r)) * χ (mkT (pivVar j)) := by
      simp only [map_mul, halg]
    have h2 : χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C (f ν₀))) =
        χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C r)) *
          χ (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν) (C ν)) := by
      rw [← hr, map_mul, map_mul, map_mul]
    exact (congrArg (· * _) h2).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (mul_div_cancel₀ _ hν)).trans h1.symm))
  have htp : ((χ.comp (algebraMap (MvPolynomial (Fin e) R) (TwistQuot p c ν))).comp C).comp f =
      ((χ.comp mkT).comp (C.comp C)).comp f :=
    RingHom.ext fun r => by simp only [RingHom.comp_apply, halg]
  dsimp only [twistQuotWord, twistWordFun]
  simp only [← htp, RingHom.comp_apply, hin r₁ ν₁' hr₁, hin r₃ ν₃' hr₃]

end Word

end Singularity.Charts.Letter
