/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ConfigurationLater
import Singularity.Charts.Proof.ConfigurationLaterFlows
import Singularity.Charts.Proof.PolynomialPush
import Singularity.Charts.Proof.PushFullInputs
import Singularity.Charts.Proof.RescaledIntegral

/-!
# The later configuration keeps polynomial models

Let `P` be a push of a configuration `X` over a tower record `R`. A polynomial model `(t, θ, M)`
of a formal flow `α_l` of `K` whose generators lie in the ring of `C₁` gives the polynomial model
`((Q t, u), Q θ, M)` of the later formal flow `α'_l` of `Q(K)(u)`. So if every `α_l` has such a
model, the later configuration has polynomial models.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.absVal_Q_sub_lt_one`: on a push, `Q` moves each element
  of the ring of `C₃` by less than `1`.
* `Charts.Descent.PushView.IsPushCoreView.absVal_Q_eq_one`: so `Q` keeps the elements of that
  ring of absolute value `1` at absolute value `1`.
* `Charts.FormalFlow.IsPolynomialModel.of_cast`: a polynomial model of a cast flow is one of the
  flow.
* `Charts.Configuration.PushData.IsPush.isPolynomialModel_later`: the later polynomial model of a
  formal flow.
* `Charts.Configuration.PushData.IsPush.hasPolynomialModels_later`: the later configuration has
  polynomial models.

## The proofs

On the ring of `C₃` the map `Q` is the Henselian top lift at an admissible point, whose value is
within `1` of its residue, here the element itself. Since `k[t, θ]` lies in the ring of `C₁`,
hence of `C₃`, the map `Q` keeps `|·| ≤ 1` and `|·| = 1` there, so the model moves to `Q(K)`
along the transported flow (`Charts.FormalFlow.IsPolynomialModel.map`). The later flow agrees
with that flow on `Q(K)` and fixes `u`, which is Gauss of radius `r < 1` over `Q(K)`, so the
model extends to `Q(K)(u)` (`Charts.FormalFlow.IsPolynomialModel.adjoinTuple`).
-/

open NNReal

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
  {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **`Q` is close to the identity on `C₃`.** On a push, `|Q f - f| < 1` for every `f` of `K(u)`
in the ring of `C₃`. -/
theorem absVal_Q_sub_lt_one (f : adjoinTuple K ![P.u]) (hf : (f : Ω) ∈ R.C₃.ring) :
    absVal (P.Q f - (f : Ω)) < 1 := by
  have hK : (f : Ω) ∈ K := Chart.ring_subset_of_model_subset R.mono.2.2.1.model.2.1 hf
  obtain ⟨hlt, -⟩ := (R.h₄.hens ⟨⟨f, hK⟩, mem_chartSub.2 hf⟩).absVal_sub_lt_and_le_one
    hP.isAdmissiblePoint_top
  rw [extendPt, MvPolynomial.eval₂Hom_C] at hlt
  rw [hP.Q_top ⟨⟨f, hK⟩, mem_chartSub.2 hf⟩ f rfl]
  exact hlt

/-- On a push, `Q` keeps the elements of absolute value `1` of the ring of `C₃` at absolute
value `1`. -/
theorem absVal_Q_eq_one (f : adjoinTuple K ![P.u]) (hf : (f : Ω) ∈ R.C₃.ring)
    (h1 : absVal (f : Ω) = 1) : absVal (P.Q f) = 1 :=
  (Valuation.map_eq_of_sub_lt _ ((hP.absVal_Q_sub_lt_one f hf).trans_eq h1.symm)).trans h1

end Descent.PushView.IsPushCoreView

/-- A polynomial model of the cast of a formal flow is a polynomial model of the flow. -/
theorem FormalFlow.IsPolynomialModel.of_cast {L L' : IntermediateField k Ω} (h : L = L')
    {F : FormalFlow L} {D : ℕ} {t : Fin D → Ω} {θ : Ω} {M : Polynomial (MvPolynomial (Fin D) k)}
    (hF : (F.cast h).IsPolynomialModel t θ M) : F.IsPolynomialModel t θ M := by
  subst h
  exact hF

namespace Configuration.PushData

variable {X : Configuration k κ} {P : X.PushData}
  {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}

/-- **The later polynomial model.** Let `P` be a push of the configuration `X` and `(t, θ, M)` a
polynomial model of the formal flow `α_l` whose generators lie in the ring of `C₁`. Then
`((Q t, u), Q θ, M)` is a polynomial model of the later formal flow `α'_l`. -/
theorem IsPush.isPolynomialModel_later (hX : X.IsConfiguration G n) (hP : P.IsPush G)
    {l : Fin X.m} {D : ℕ} {t : Fin D → Ω} {θ : Ω} {M : Polynomial (MvPolynomial (Fin D) k)}
    (hF : (X.α l).IsPolynomialModel t θ M)
    (hC₁ : insert θ (Set.range t) ⊆ (P.R.C₁.ring : Set Ω)) :
    (P.α' l).IsPolynomialModel (Fin.append (fun i => P.V.QK ⟨t i, hF.mem_t i⟩) ![P.V.u])
      (P.V.QK ⟨θ, hF.mem_θ⟩) (M.map (MvPolynomial.rename (Fin.castAdd 1)).toRingHom) := by
  have hC := hP.view.isPushCoreView
  have hL := P.laterField_eq hC
  obtain ⟨x, hx⟩ := hX.lawConst_mem l
  have hc := (X.α l).absVal_equivFieldRange_lawConst_le_one P.V.QK hx
  let F₁ : FormalFlow P.V.field := (X.α l).transportOf P.V.QK.equivFieldRange hc
  have hQ (g : X.field) : ((P.V.QK.equivFieldRange.toAlgHom g : P.V.QK.fieldRange) : Ω) =
      P.V.QK g :=
    (congrArg Subtype.val (AlgEquiv.toAlgHom_apply (e := P.V.QK.equivFieldRange) g)).trans
      (P.V.QK.equivFieldRange_apply_coe g)
  have hcoeff (f : X.field) (e : ℕ) : seriesCoeff P.V.field F₁.toAlgHom e (P.V.QK f) =
      P.V.QK (PowerSeries.coeff e ((X.α l).toAlgHom f)) := by
    rw [← hQ f, ← hQ]
    exact ((X.α l).isPushforward_transportOf P.V.QK.equivFieldRange hc).seriesCoeff_eq f e
  -- On `k[t, θ]`, which lies in the ring of `C₃`, `Q` keeps `|·| ≤ 1` and `|·| = 1`.
  have hR (f : X.field) (hf : (f : Ω) ∈ Algebra.adjoin k (insert θ (Set.range t))) :
      ((IntermediateField.inclusion (le_adjoinTuple X.field ![P.V.u]) f :
        adjoinTuple X.field ![P.V.u]) : Ω) ∈ P.R.C₃.ring :=
    P.R.ring_C₁_subset_C₃ (Algebra.adjoin_le hC₁ hf)
  have h₁ := hF.map (F' := F₁) P.V.QK rfl hcoeff
    (fun f hf => (hC.absVal_Q_le_one (IntermediateField.inclusion (le_adjoinTuple _ _) f)
      (hR f hf)).1)
    (fun f hf h1 => hC.absVal_Q_eq_one (IntermediateField.inclusion (le_adjoinTuple _ _) f)
      (hR f hf) h1)
  refine FormalFlow.IsPolynomialModel.of_cast hL
    (h₁.adjoinTuple hC.isGaussTuple_u (fun _ => hC.r_lt_one.le) (fun y hy e => ?_) fun j => ?_)
  · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 (show y ∈ P.V.QK.fieldRange from hy)
    refine (FormalFlow.seriesCoeff_cast hL (P.α' l) e _).trans (Eq.trans ?_ (hcoeff f e).symm)
    rw [P.QK_eq_pushFun f, P.QK_eq_pushFun]
    exact (hP.α'_coeff l f f.2 e).trans
      (congrArg (pushFun P.V.Q) (FormalFlow.seriesCoeff_coe (X.α l) e f))
  · -- The later flow fixes `u`, so its series at `u` is the constant `u`.
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hs := seriesCoeff_of_fixed (x := P.V.u) (mem_adjoinTuple P.V.field ![P.V.u] 0)
      (FormalFlow.cast_fix hL (P.α' l) (hP.α'_u l))
    rw [Matrix.cons_val_zero]
    refine ⟨fun e => (congrArg (· ∈ _) (hs e)).mpr ?_, 0, fun e he => (hs e).trans ?_⟩
    · split_ifs
      exacts [mem_localRing_of_mem (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨Fin.natAdd D 0, Fin.append_right _ _ 0⟩)), zero_mem _,
        zero_mem _]
    · simp [he.ne']

/-- **The later configuration has polynomial models.** On a push of the configuration `X`, if
every formal flow `α_l` has a polynomial model whose generators lie in the ring of `C₁`, then
the later configuration has polynomial models. -/
theorem IsPush.hasPolynomialModels_later (hX : X.IsConfiguration G n) (hP : P.IsPush G)
    (hM : ∀ l, ∃ (D : ℕ) (t : Fin D → Ω) (θ : Ω) (M : Polynomial (MvPolynomial (Fin D) k)),
      (X.α l).IsPolynomialModel t θ M ∧ insert θ (Set.range t) ⊆ (P.R.C₁.ring : Set Ω))
    {q' g' A'} : (P.later q' g' A').HasPolynomialModels := fun l => by
  obtain ⟨D, t, θ, M, hF, hC₁⟩ := hM l
  exact ⟨_, _, _, _, hP.isPolynomialModel_later hX hF hC₁⟩

end Configuration.PushData

end

end Singularity.Charts
