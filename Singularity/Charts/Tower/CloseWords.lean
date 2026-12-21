/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussFlow
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Proof.GroupLawNear
import Singularity.Charts.Proof.HenselFunFinite
import Singularity.Charts.Proof.HenselFunRing
import Singularity.Charts.Tower.GaussFiberNear
import Singularity.Charts.Tower.HenselMapTest
import Singularity.Charts.Tower.ThetaError

/-!
# The words of the closeness clauses

The clauses `close_add` and `close_A` of a chart tower compare a point moved twice with a point
moved once, or two points moved in two orders. This file gives the two inputs of the bound of
such a free word that do not depend on the chain of charts.

* `Tower.exists_theta_gauss`: at one Gauss tuple the pushed action is additive on `K` up to some
  `ϑ < 1`, and the extra letters commute with it up to `ϑ`.
* `Tower.twoMove`, `Tower.addWord`, `Tower.comWord`: the words, read through lifts to charts.
* `Tower.isHenselFun_addWord`, `Tower.isHenselFun_comWord`: the words are Henselian functions of
  their base point and their parameters.

This is part of the R1 route for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial Cardinal

universe u

namespace Singularity.Charts.Tower

open Letter HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### The bounds on `K` -/

section Gauss

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a}

/-- **Additivity at one pair.** For `|s₀|, |s₀'| ≤ 1` there is `ϑ < 1` with
`|Θ(K, s₀ + s₀') f - Θ(Θ(K, s₀), s₀') f| ≤ ϑ |f|` for every `f ∈ K`. -/
theorem exists_absVal_act_add_sub_le (P : PushAxioms p K a FF) {s₀ s₀' : Fin P.e → Ω}
    (hs₀ : ∀ i, absVal (s₀ i) ≤ 1) (hs₀' : ∀ i, absVal (s₀' i) ≤ 1) :
    ∃ ϑ : ℝ≥0, ϑ < 1 ∧ ∀ f : K,
      absVal (P.Θ.act (IntermediateField.val K) (s₀ + s₀') f -
        P.Θ.act (P.Θ.act (IntermediateField.val K) s₀) s₀' f) ≤ ϑ * absVal (f : Ω) := by
  have hpt : IsPt (IntermediateField.val K) := fun _ => rfl
  obtain ⟨ϑ, hϑ, h⟩ := P.add _ s₀ s₀' hpt hs₀ hs₀'
  exact ⟨ϑ, hϑ, fun f => (h f).trans_eq
    (congrArg (ϑ * ·) (P.Θ.isPt_act (P.Θ.isPt_act hpt hs₀) hs₀' f))⟩

/-- A Gauss pair of radius `1` over `L`, as the two halves of one Gauss tuple. -/
private theorem exists_isGaussTuple_append (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) {L : IntermediateField k Ω} (hL : Algebra.trdeg k L ≤ ℵ₀)
    (m : ℕ) : ∃ s₀ s₀' : Fin m → Ω, IsGaussTuple L (Fin.append s₀ s₀') 1 ∧
      IsGaussTuple L s₀ 1 ∧ IsGaussTuple L s₀' 1 := by
  obtain ⟨z, hz⟩ : ∃ z : Fin (m + m) → Ω, IsGaussTuple L z 1 :=
    let ⟨_, h⟩ := exists_isGaussTuple h0 h1 hL (fun _ : Fin (m + m) => (1 : ℝ≥0)) fun _ => one_pos
    ⟨_, h⟩
  refine ⟨fun i => z (Fin.castAdd m i), fun i => z (Fin.natAdd m i), ?_,
    hz.comp (Fin.castAdd_injective m m), hz.comp (Fin.natAdd_injective m m)⟩
  rwa [Fin.append_castAdd_natAdd]

/-- A Gauss tuple `s₀` of radius `1` over `L` grows by a Gauss element `c₀` over `L(s₀)`. -/
private theorem exists_isGaussTuple_snoc (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) {L : IntermediateField k Ω} (hL : Algebra.trdeg k L ≤ ℵ₀)
    {m : ℕ} {s₀ : Fin m → Ω} (hs₀ : IsGaussTuple L s₀ 1) :
    ∃ c₀ : Ω, IsGaussTuple (adjoinTuple L s₀) ![c₀] 1 ∧
      IsGaussTuple L (Fin.snoc (α := fun _ => Ω) s₀ c₀) 1 := by
  obtain ⟨w, hw⟩ : ∃ w : Fin 1 → Ω, IsGaussTuple (adjoinTuple L s₀) w 1 :=
    let ⟨_, h⟩ := exists_isGaussTuple h0 h1 (trdeg_adjoinTuple_le_aleph0 hL s₀)
      (fun _ : Fin 1 => (1 : ℝ≥0)) fun _ => one_pos
    ⟨_, h⟩
  have hw' : ![w 0] = w := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have h := hs₀.snoc (v := w 0) (c' := 1)
    (hw.comp (f := fun _ : Unit => (0 : Fin 1)) fun _ _ _ => rfl)
  have h1s : Fin.snoc (α := fun _ => ℝ≥0) (1 : Fin m → ℝ≥0) 1 = 1 :=
    funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
  rw [h1s] at h
  exact ⟨w 0, hw'.symm ▸ hw, h⟩

variable [Fact p.Prime] [CharP k p] [PerfectRing k p] [IsAlgClosed κ]

/-- **The extra letters commute with `Θ` at one tuple.** For a Gauss tuple `s₀` over `K(a)` and a
Gauss element `c₀` over `K(a)(s₀)`, there is `ϑ < 1` with
`|ℓA_i(Θ(K, s₀), c₀) f - Θ(ℓA_i(K, c₀), s₀) f| ≤ ϑ |f|` for every `i` and `f ∈ K`. -/
theorem exists_absVal_act_comm_sub_le (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hK : Algebra.trdeg k K ≤ ℵ₀) (ha : IsGaussTuple K a 1)
    (P : PushAxioms p K a FF) {nA : ℕ} (ℓA : Fin nA → HenselianPointAction K 1)
    (hℓA : ∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) {s₀ : Fin P.e → Ω}
    (hs₀ : IsGaussTuple (adjoinTuple K a) s₀ 1) {c₀ : Ω}
    (hc₀ : IsGaussTuple (adjoinTuple (adjoinTuple K a) s₀) ![c₀] 1) :
    ∃ ϑ : ℝ≥0, ϑ < 1 ∧ ∀ i (f : K),
      absVal ((ℓA i).act (P.Θ.act (IntermediateField.val K) s₀) ![c₀] f -
        P.Θ.act ((ℓA i).act (IntermediateField.val K) ![c₀]) s₀ f) ≤ ϑ * absVal (f : Ω) := by
  have hκ : IsLarge k κ := isLarge_model (p := p) h0 h1
  have hpt : IsPt (IntermediateField.val K) := fun _ => rfl
  have hs : ∀ i, absVal (s₀ i) ≤ 1 := fun i => (hs₀.absVal_eq i).le
  obtain ⟨ϑ, hϑ, h⟩ := gaussFiberNearA k κ p h0 h1 K N a ha n FF P s₀ hs₀ c₀ hc₀
  refine ⟨ϑ, hϑ, fun i f => ?_⟩
  obtain ⟨t, j, hgr, -, hmv⟩ := hℓA i
  obtain ⟨⟨Q₁, h₁⟩, Q₂, h₂⟩ := P.exists_moves_update hκ hK ha hs₀ hc₀ t j
  have hoff : ∀ l, l ≠ j → Function.update a j c₀ l = a l := fun l hl =>
    Function.update_of_ne hl _ _
  have e₁ := hmv _ _ _ hpt hoff h₁
  have e₂ := hmv _ _ _ (P.Θ.isPt_act hpt hs) hoff h₂
  rw [Function.update_self] at e₁ e₂
  subst e₁ e₂
  exact (h t j hgr _ _ h₁ h₂ f).trans_eq (congrArg (ϑ * ·) (P.Θ.isPt_act h₁.isPt hs f))

/-- **The Gauss tuples and the constant.** There are a Gauss pair `s₀, s₀'` over `K(a)`, a Gauss
element `c₀` over `K(a)(s₀)` and one `ϑ < 1` that bounds both the additivity and the
commutation at them. The tuples of the words are `Fin.append s₀ s₀'` and `Fin.snoc s₀ c₀`. -/
theorem exists_theta_gauss (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : Algebra.trdeg k K ≤ ℵ₀) (ha : IsGaussTuple K a 1) (P : PushAxioms p K a FF) {nA : ℕ}
    (ℓA : Fin nA → HenselianPointAction K 1)
    (hℓA : ∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) :
    ∃ (s₀ s₀' : Fin P.e → Ω) (c₀ : Ω) (ϑ : ℝ≥0), ϑ < 1 ∧
      IsGaussTuple (adjoinTuple K a) (Fin.append s₀ s₀') 1 ∧
      IsGaussTuple (adjoinTuple K a) (Fin.snoc (α := fun _ => Ω) s₀ c₀) 1 ∧
      (∀ f : K, absVal (P.Θ.act (IntermediateField.val K) (s₀ + s₀') f -
        P.Θ.act (P.Θ.act (IntermediateField.val K) s₀) s₀' f) ≤ ϑ * absVal (f : Ω)) ∧
      ∀ i (f : K), absVal ((ℓA i).act (P.Θ.act (IntermediateField.val K) s₀) ![c₀] f -
        P.Θ.act ((ℓA i).act (IntermediateField.val K) ![c₀]) s₀ f) ≤ ϑ * absVal (f : Ω) := by
  obtain ⟨s₀, s₀', hss, hs₀, hs₀'⟩ := exists_isGaussTuple_append h0 h1
    (trdeg_adjoinTuple_le_aleph0 hK a) P.e
  obtain ⟨c₀, hc₀, hsn⟩ := exists_isGaussTuple_snoc h0 h1 (trdeg_adjoinTuple_le_aleph0 hK a) hs₀
  obtain ⟨ϑa, hϑa, ha'⟩ := exists_absVal_act_add_sub_le P (fun i => (hs₀.absVal_eq i).le)
    fun i => (hs₀'.absVal_eq i).le
  obtain ⟨ϑb, hϑb, hb'⟩ := exists_absVal_act_comm_sub_le h0 h1 hK ha P ℓA hℓA hs₀ hc₀
  refine ⟨s₀, s₀', c₀, max ϑa ϑb, max_lt hϑa hϑb, hss, hsn, fun f => ?_, fun i f => ?_⟩
  · exact (ha' f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
  · exact (hb' i f).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)

end Gauss

/-! ### The words -/

section Words

variable {K : IntermediateField k (HahnSeries ℝ κ)} {D₀ D₁ D₂ : Chart k κ} {e e₀ e₁ : ℕ}

/-- **Two moves.** The lift `T₀` at the point made by the lift `T₁` at `(β, x₁)`, with the input
`x₂` scaled by `Y` at `(β, x₁)`. With `Y` the unit of `T₁` at a monomial `ν₀`, this is the move by
`ν₀ x₂` of the move by `x₁`. -/
noncomputable def twoMove
    (T₀ : (MvPolynomial (Fin e₀) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω)
    (T₁ : (MvPolynomial (Fin e₁) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω)
    (Y : (MvPolynomial (Fin e₁) (chartSub K D₂) →+* Ω) → Ω)
    (β : chartSub K D₂ →+* Ω) (x₁ : Fin e₁ → Ω) (x₂ : Fin e₀ → Ω) : chartSub K D₀ →+* Ω :=
  T₀ (extendPt (T₁ (extendPt β x₁)) fun l => Y (extendPt β x₁) * x₂ l)

/-- **The word of `close_add`** at `f`: two moves by `c₁ z₁` and then `c₀ z₂`, minus one move by
`c₀ (z₁ + z₂)`, where `z₁` and `z₂` are the two halves of `z`. -/
noncomputable def addWord
    (T₀ : (MvPolynomial (Fin e) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω)
    (T₁ : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω)
    (Y : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → Ω) (h : D₁.ring ≤ D₂.ring)
    (f : chartSub K D₀) (β : chartSub K D₂ →+* Ω) (c₁ c₀ : Ω) (z : Fin (e + e) → Ω) : Ω :=
  twoMove T₀ T₁ Y β (fun l => c₁ * z (Fin.castAdd e l)) (fun l => c₀ * z (Fin.natAdd e l)) f -
    T₀ (extendPt (β.comp (chartSubIncl K h)) fun l =>
      c₀ * (z (Fin.castAdd e l) + z (Fin.natAdd e l))) f

/-- **The word of `close_A`** at `f`: the move by `c₀ s` after the extra move by `cA₁ c`, minus the
extra move by `cA₀ c` after the move by `c₁ s`, where `s` is the first `e` entries of `z` and `c`
the last. -/
noncomputable def comWord
    (T₀ : (MvPolynomial (Fin e) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω)
    (T₁ : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω)
    (TA₀ : (MvPolynomial (Fin 1) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω)
    (TA₁ : (MvPolynomial (Fin 1) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω)
    (Y : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → Ω)
    (YA : (MvPolynomial (Fin 1) (chartSub K D₂) →+* Ω) → Ω)
    (f : chartSub K D₀) (β : chartSub K D₂ →+* Ω) (cA₁ c₀ c₁ cA₀ : Ω) (z : Fin (e + 1) → Ω) : Ω :=
  twoMove T₀ TA₁ YA β (fun _ => cA₁ * z (Fin.last e)) (fun l => c₀ * z l.castSucc) f -
    twoMove TA₀ T₁ Y β (fun l => c₁ * z l.castSucc) (fun _ => cA₀ * z (Fin.last e)) f

variable {A : Type u} [CommRing A] {I : Ideal A}

private theorem extendPt_comp (χ : A →+* Ω) {R : Type u} [CommRing R] (φ : R →+* A) {m : ℕ}
    (q : Fin m → A) : extendPt (χ.comp φ) (fun l => χ (q l)) = χ.comp (eval₂Hom φ q) :=
  ringHom_ext (fun r => by simp [extendPt]) fun l => by simp [extendPt]

private theorem le_comap_eval₂Hom {D : Chart k κ} {φ : chartSub K D →+* A}
    (hφ : ∀ r : chartSub K D, absVal ((r : K) : Ω) < 1 → φ r ∈ I) {m : ℕ} (q : Fin m → A) :
    ballCIdeal (chartSub K D) m ≤ I.comap (eval₂Hom φ q) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, eval₂Hom_C]
  exact hφ r hr

/-- **One move is Henselian** in a base point `χ ∘ φ` and inputs `χ q`, when `φ` sends small
elements into `I`. -/
theorem isHenselFun_oneMove {ℓ₀ : HenselianPointAction K e₀} {μ₀ : chartSub K D₁}
    {T₀ : (MvPolynomial (Fin e₀) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω}
    (h₀ : IsActionLift K ℓ₀ D₀ D₁ μ₀ T₀) (φ : chartSub K D₁ →+* A)
    (hφ : ∀ r : chartSub K D₁, absVal ((r : K) : Ω) < 1 → φ r ∈ I) (q : Fin e₀ → A)
    (f : chartSub K D₀) :
    ∃ b, IsHenselFun I (fun χ => T₀ (extendPt (χ.comp φ) fun l => χ (q l)) f) b :=
  ⟨_, ((h₀.hens f).comp_ringHom (eval₂Hom φ q) (le_comap_eval₂Hom hφ q)).congr fun χ _ => by
    rw [extendPt_comp]⟩

/-- **Two moves are Henselian** in a base point `χ ∘ φ` and inputs `χ q₁`, `χ q₂`, for lifts `T₀`
and `T₁` and a Henselian `Y`. -/
theorem isHenselFun_twoMove {ℓ₀ : HenselianPointAction K e₀} {ℓ₁ : HenselianPointAction K e₁}
    {μ₀ : chartSub K D₁} {μ₁ : chartSub K D₂}
    {T₀ : (MvPolynomial (Fin e₀) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω}
    {T₁ : (MvPolynomial (Fin e₁) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω}
    {Y : (MvPolynomial (Fin e₁) (chartSub K D₂) →+* Ω) → Ω}
    {y₀ : MvPolynomial (Fin e₁) (chartSub K D₂)} (h₀ : IsActionLift K ℓ₀ D₀ D₁ μ₀ T₀)
    (h₁ : IsActionLift K ℓ₁ D₁ D₂ μ₁ T₁) (hY : IsHenselFun (ballCIdeal (chartSub K D₂) e₁) Y y₀)
    (φ : chartSub K D₂ →+* A) (hφ : ∀ r : chartSub K D₂, absVal ((r : K) : Ω) < 1 → φ r ∈ I)
    (q₁ : Fin e₁ → A) (q₂ : Fin e₀ → A) (f : chartSub K D₀) :
    ∃ b, IsHenselFun I (fun χ => twoMove T₀ T₁ Y (χ.comp φ) (fun l => χ (q₁ l))
      (fun l => χ (q₂ l)) f) b := by
  have hψ := le_comap_eval₂Hom hφ q₁
  have F1 := (IsHenselFamily.ofRingHom (κ := κ) (eval₂Hom φ q₁) hψ).comp h₁.isHenselFamily
  have F2 := F1.eval₂Hom (fun χ l => Y (χ.comp (eval₂Hom φ q₁)) * χ (q₂ l))
    (fun l => eval₂Hom φ q₁ y₀ * q₂ l) fun l => (hY.comp_ringHom _ hψ).mul (isHenselFun_apply _)
  have hle : ballCIdeal (chartSub K D₁) e₀ ≤ Ideal.map (C : chartSub K D₁ →+* _)
      (RingHom.ker ((Ideal.Quotient.mk (ballCIdeal (chartSub K D₂) e₁)).comp
        (C.comp (chartSubIncl K h₁.ring_le)))) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (C_mem_ballCIdeal hr)
  have F2' : IsHenselFamily I (ballCIdeal (chartSub K D₁) e₀) _ _ :=
    ⟨F2.1, fun b hb => F2.2 b (hle hb)⟩
  have F3 := F2'.comp h₀.isHenselFamily
  obtain ⟨b, hb⟩ := F3.exists_isHenselFun ⟨f, isHenselFun_apply f⟩
  exact ⟨b, hb.congr fun χ _ => by rw [twoMove, extendPt_comp]; rfl⟩

/-- **The word of `close_add` is Henselian** in a base point `χ ∘ φ`, scalars `χ a₁`, `χ a₀` and
parameters `χ w`. -/
theorem isHenselFun_addWord {ℓ₀ ℓ₁ : HenselianPointAction K e} {μ₀ : chartSub K D₁}
    {μ₁ : chartSub K D₂}
    {T₀ : (MvPolynomial (Fin e) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω}
    {T₁ : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω}
    {Y : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → Ω}
    {y₀ : MvPolynomial (Fin e) (chartSub K D₂)} (h₀ : IsActionLift K ℓ₀ D₀ D₁ μ₀ T₀)
    (h₁ : IsActionLift K ℓ₁ D₁ D₂ μ₁ T₁) (hY : IsHenselFun (ballCIdeal (chartSub K D₂) e) Y y₀)
    (φ : chartSub K D₂ →+* A) (hφ : ∀ r : chartSub K D₂, absVal ((r : K) : Ω) < 1 → φ r ∈ I)
    (a₁ a₀ : A) (w : Fin (e + e) → A) (f : chartSub K D₀) :
    ∃ b, IsHenselFun I (fun χ => addWord T₀ T₁ Y h₁.ring_le f (χ.comp φ) (χ a₁) (χ a₀)
      fun l => χ (w l)) b := by
  obtain ⟨b₁, hb₁⟩ := isHenselFun_twoMove h₀ h₁ hY φ hφ (fun l => a₁ * w (Fin.castAdd e l))
    (fun l => a₀ * w (Fin.natAdd e l)) f
  obtain ⟨b₂, hb₂⟩ := isHenselFun_oneMove h₀ (φ.comp (chartSubIncl K h₁.ring_le))
    (fun r hr => hφ _ hr) (fun l => a₀ * (w (Fin.castAdd e l) + w (Fin.natAdd e l))) f
  exact ⟨_, (hb₁.add hb₂.neg).congr fun χ _ => by
    simp only [addWord, map_mul, map_add, sub_eq_add_neg, RingHom.comp_assoc]⟩

/-- **The word of `close_A` is Henselian** in a base point `χ ∘ φ`, scalars `χ aA₁`, `χ a₀`,
`χ a₁`, `χ aA₀` and parameters `χ w`. -/
theorem isHenselFun_comWord {ℓ₀ ℓ₁ : HenselianPointAction K e}
    {ℓA₀ ℓA₁ : HenselianPointAction K 1} {μ₀ μA₀ : chartSub K D₁} {μ₁ μA₁ : chartSub K D₂}
    {T₀ : (MvPolynomial (Fin e) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω}
    {T₁ : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω}
    {TA₀ : (MvPolynomial (Fin 1) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω}
    {TA₁ : (MvPolynomial (Fin 1) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω}
    {Y : (MvPolynomial (Fin e) (chartSub K D₂) →+* Ω) → Ω}
    {YA : (MvPolynomial (Fin 1) (chartSub K D₂) →+* Ω) → Ω}
    {y₀ : MvPolynomial (Fin e) (chartSub K D₂)} {yA₀ : MvPolynomial (Fin 1) (chartSub K D₂)}
    (h₀ : IsActionLift K ℓ₀ D₀ D₁ μ₀ T₀) (h₁ : IsActionLift K ℓ₁ D₁ D₂ μ₁ T₁)
    (hA₀ : IsActionLift K ℓA₀ D₀ D₁ μA₀ TA₀) (hA₁ : IsActionLift K ℓA₁ D₁ D₂ μA₁ TA₁)
    (hY : IsHenselFun (ballCIdeal (chartSub K D₂) e) Y y₀)
    (hYA : IsHenselFun (ballCIdeal (chartSub K D₂) 1) YA yA₀)
    (φ : chartSub K D₂ →+* A) (hφ : ∀ r : chartSub K D₂, absVal ((r : K) : Ω) < 1 → φ r ∈ I)
    (aA₁ a₀ a₁ aA₀ : A) (w : Fin (e + 1) → A) (f : chartSub K D₀) :
    ∃ b, IsHenselFun I (fun χ => comWord T₀ T₁ TA₀ TA₁ Y YA f (χ.comp φ) (χ aA₁) (χ a₀) (χ a₁)
      (χ aA₀) fun l => χ (w l)) b := by
  obtain ⟨b₁, hb₁⟩ := isHenselFun_twoMove h₀ hA₁ hYA φ hφ (fun _ => aA₁ * w (Fin.last e))
    (fun l => a₀ * w l.castSucc) f
  obtain ⟨b₂, hb₂⟩ := isHenselFun_twoMove hA₀ h₁ hY φ hφ (fun l => a₁ * w l.castSucc)
    (fun _ => aA₀ * w (Fin.last e)) f
  exact ⟨_, (hb₁.add hb₂.neg).congr fun χ _ => by
    simp only [comWord, map_mul, sub_eq_add_neg]⟩

end Words

end Singularity.Charts.Tower
