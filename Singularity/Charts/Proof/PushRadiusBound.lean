/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChartExchangeChart
import Singularity.Charts.Proof.ConfigurationLater
import Singularity.Charts.Proof.PushCentred
import Singularity.Charts.Proof.RadiusProperties

/-!
# The radius clause of a configuration from that of a push

The later configuration of a push `P` of a configuration `X` has the constant `√γ` and the
formal flows `α'`. This file shows that the radius clause of a conclusion for the later
configuration gives the radius clause for `X` at `γ`, once the chart `C₂` of the tower record is
adapted to a finite set of elements of `K` chosen from `X` alone.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.absVal_QK_of_isMonomial_zpow`: on a push, `Q` keeps the
  absolute value of every monomial of `C₂` in `K`, with exponents of any sign.
* `Charts.Configuration.PushData.IsPush.exists_isPushforward`: on a push, `Q` on `K` is a
  `k`-algebra map into the later field, and each `α'_l` is a pushforward of `α_l` along it.
* `Charts.FormalFlow.lt_mul_mul_of_radius_lt_mul`: the radius clause passes back through a
  pushforward whose radius is less than `g r`, at the cost of a factor `g`.
* `Charts.Configuration.IsConfiguration.exists_radius_witnesses`: a finite set `S₂` of non-zero
  elements of `K` such that, on every push whose chart `C₂` is adapted to `S₂`, the radius clause
  at `√γ` for `α'_l` gives the radius clause at `γ` for `α_l`.

## The proofs

A monomial `e ∏ z_i^{m_i}` of `C₂` times `∏ z_i^{(-m_i)₊}` is `e ∏ z_i^{(m_i)₊}`. Both factors lie
in the ring of `C₂` and are monomials of `C₂`, where `Q` keeps absolute values
(`Charts.Descent.PushView.IsPushCoreView.absVal_QK_of_isMonomial`).

For `S₂` take the witness sets of the semicontinuity of the radius (`exists_finset_radius_lt_mul`)
at `g = √γ`, without `0`. On an adapted push the radius of `α'_l` is then below `√γ r(α_l)`. Let
`α_l` fail to be norm-nonincreasing at `s`, so `r(α_l) ≤ s`. If the radius of `α'_l` is below its
cap, then `α'_l` fails at `s' = min(√γ r(α_l), cap)`, so `c < √γ s' ≤ γ r(α_l)`. Otherwise the cap
clause gives `c ≤ cap = r(α'_l) < √γ r(α_l) ≤ γ r(α_l)`. In both cases `γ r(α_l) ≤ γ s`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent.PushView.IsPushCoreView

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : Tower.TowerData p K a FF ℓA}
  {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- On a push, `|Q x| = |x|` for every monomial `x ∈ K` of `C₂`, with exponents of any sign. -/
theorem absVal_QK_of_isMonomial_zpow (x : K) (hm : IsMonomial R.C₂ (x : Ω)) :
    absVal (P.QK x) = absVal (x : Ω) := by
  have hC := R.mono.2.1.toIsRegularLocalChart
  have hK : ∀ f ∈ R.C₂.ring, f ∈ K := fun f hf =>
    Chart.ring_subset_of_model_subset R.mono.2.1.model.2.1 hf
  obtain ⟨e, he, m, hx⟩ := hm
  have hzpow : ∀ i, R.C₂.z i ^ m i * R.C₂.z i ^ (-m i).toNat = R.C₂.z i ^ (m i).toNat :=
    fun i => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hC.z_ne_zero i)]
      congr 1
      omega
  have hnum : e * ∏ i, R.C₂.z i ^ (m i).toNat ∈ R.C₂.ring :=
    mul_mem he.1 (prod_mem fun i _ => pow_mem (hC.z_mem i) _)
  have hden : ∏ i, R.C₂.z i ^ (-m i).toNat ∈ R.C₂.ring :=
    prod_mem fun i _ => pow_mem (hC.z_mem i) _
  have key : (x : Ω) * ∏ i, R.C₂.z i ^ (-m i).toNat = e * ∏ i, R.C₂.z i ^ (m i).toNat := by
    rw [hx, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [hzpow]
  have hkey : x * ⟨_, hK _ hden⟩ = ⟨_, hK _ hnum⟩ :=
    Subtype.ext (by rw [MulMemClass.coe_mul]; exact key)
  have h1 := congrArg (fun y => absVal (P.QK y)) hkey
  simp only [map_mul] at h1
  rw [hP.absVal_QK_of_isMonomial ⟨_, hK _ hden⟩ hden (isMonomial_of_eq_mul_prod
      (β := fun i => (-m i).toNat) (isUnitIn_one (A := R.C₂.model)) (one_mul _).symm),
    hP.absVal_QK_of_isMonomial ⟨_, hK _ hnum⟩ hnum
      (isMonomial_of_eq_mul_prod (β := fun i => (m i).toNat) he rfl)] at h1
  have h2 := congrArg absVal key
  rw [map_mul] at h2
  have h0 : absVal (∏ i, R.C₂.z i ^ (-m i).toNat) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hC.z_ne_zero i))
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

end Descent.PushView.IsPushCoreView

namespace Configuration.PushData

variable {X : Configuration k κ} {P : X.PushData} {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- On a push, `Q` on `K` is a `k`-algebra map into the later field, and each `α'_l` is a
pushforward of `α_l` along it. -/
theorem IsPush.exists_isPushforward (hP : P.IsPush G) :
    ∃ Q : X.field →ₐ[k] P.laterField, (∀ f, (Q f : Ω) = P.V.QK f) ∧
      ∀ l, (X.α l).IsPushforward Q (P.α' l) := by
  have hmem : ∀ f : X.field, P.V.QK f ∈ P.laterField := fun f =>
    (pushField_eq P.V hP.view.isPushCoreView).ge
      (AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion (le_adjoinTuple _ _) f, rfl⟩)
  let Q : X.field →ₐ[k] P.laterField :=
    { toFun := fun f => ⟨P.V.QK f, hmem f⟩
      map_one' := Subtype.ext (map_one P.V.QK)
      map_mul' := fun f g => Subtype.ext (map_mul P.V.QK f g)
      map_zero' := Subtype.ext (map_zero P.V.QK)
      map_add' := fun f g => Subtype.ext (map_add P.V.QK f g)
      commutes' := fun r => Subtype.ext (P.V.QK.commutes r) }
  refine ⟨Q, fun _ => rfl, fun l => ⟨hP.cap_eq l, fun f e => Subtype.ext ?_⟩⟩
  have h1 : seriesCoeff P.laterField (P.α' l).toAlgHom e (P.V.QK f) =
      ((PowerSeries.coeff e ((P.α' l).toAlgHom (Q f)) : P.laterField) : Ω) :=
    (P.α' l).seriesCoeff_coe e (Q f)
  have h2 : seriesCoeff X.field (X.α l).toAlgHom e f =
      ((PowerSeries.coeff e ((X.α l).toAlgHom f) : X.field) : Ω) :=
    (X.α l).seriesCoeff_coe e f
  have h3 := hP.α'_coeff l f f.2 e
  rw [← P.QK_eq_pushFun f, h1, h2, ← P.QK_eq_pushFun] at h3
  exact h3

end Configuration.PushData

namespace FormalFlow

/-- **The radius clause through a pushforward.** Let `1 ≤ g`, let `F'` have radius less than
`g r(F)`, and let `c ≤ cap(F')` with `c < g s'` wherever `F'` fails to be norm-nonincreasing at
`s' > 0`. Then `c < g² s` wherever `F` fails to be norm-nonincreasing at `s`. -/
theorem lt_mul_mul_of_radius_lt_mul {L L' : IntermediateField k Ω} {F : FormalFlow L}
    {F' : FormalFlow L'} {g : ℝ≥0} (hg : 1 ≤ g) (hr : F'.radius < F.radius * g) {c : ℝ≥0}
    (hcap : c ≤ F'.cap)
    (hc : ∀ s' : ℝ≥0, 0 < s' → ¬ IsNormNonincreasingAt L' F'.toAlgHom s' → c < g * s')
    {s : ℝ≥0} (hs : ¬ IsNormNonincreasingAt L F.toAlgHom s) : c < g * g * s := by
  refine lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (F.radius_lt_of_not_isNormNonincreasingAt hs).le zero_le)
  rcases F'.radius_le_cap.lt_or_eq with hlt | heq
  · have hs' : F'.radius < min (F.radius * g) F'.cap := lt_min hr hlt
    have hn : ¬ IsNormNonincreasingAt L' F'.toAlgHom (min (F.radius * g) F'.cap) := fun h =>
      not_le.2 hs' ((F'.isNormNonincreasingAt_iff (min_le_right _ _)).1 h)
    calc c < g * min (F.radius * g) F'.cap := hc _ (zero_le.trans_lt hs') hn
      _ ≤ g * (F.radius * g) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
      _ = g * g * F.radius := by ring
  · calc c ≤ F'.radius := hcap.trans_eq heq.symm
      _ < F.radius * g := hr
      _ = 1 * g * F.radius := by ring
      _ ≤ g * g * F.radius :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg zero_le) zero_le

end FormalFlow

namespace Configuration

variable {X : Configuration k κ} {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}

/-- **The witnesses of the radius clause.** There is a finite set `S₂` of non-zero elements of
`K` such that, on every push whose chart `C₂` is adapted to `S₂`, the radius clause at `√γ` for
`α'_l` gives the radius clause at `γ` for `α_l`. The bound `c ≤ cap(α'_l)` is the cap clause. -/
theorem IsConfiguration.exists_radius_witnesses (hX : X.IsConfiguration G n) :
    ∃ S₂ : Finset Ω, (∀ x ∈ S₂, x ∈ X.field ∧ x ≠ 0) ∧
      ∀ P : X.PushData, P.IsPush G → (∀ x ∈ S₂, IsAdapted P.R.C₂ x) →
      ∀ l (c : ℝ≥0), c ≤ (P.α' l).cap →
      (∀ s' : ℝ≥0, 0 < s' → ¬ IsNormNonincreasingAt P.laterField (P.α' l).toAlgHom s' →
        c < NNReal.sqrt X.γ * s') →
      ∀ s : ℝ≥0, 0 < s → ¬ IsNormNonincreasingAt X.field (X.α l).toAlgHom s → c < X.γ * s := by
  classical
  have hg : 1 < NNReal.sqrt X.γ :=
    NNReal.sqrt_one.symm.trans_lt (NNReal.sqrt_lt_sqrt.2 hX.one_lt_γ)
  choose S hS using fun l => (X.α l).exists_finset_radius_lt_mul (hX.radius_pos l) hg
  refine ⟨(Finset.univ.biUnion fun l => (S l).image Subtype.val).filter (· ≠ 0),
    fun x hx => ?_, fun P hP hA l c hcap hc s _ hs => ?_⟩
  · obtain ⟨hx, hx0⟩ := Finset.mem_filter.1 hx
    obtain ⟨l, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨f.2, hx0⟩
  obtain ⟨Q, hQ, hpush⟩ := hP.exists_isPushforward
  have hr := hS l P.laterField Q (P.α' l) (hpush l) fun f hf => by
    refine (congrArg absVal (hQ f)).trans ?_
    rcases eq_or_ne (f : Ω) 0 with h0 | h0
    · have h1 : P.V.QK f = 0 := (congrArg P.V.QK (Subtype.ext h0 : f = 0)).trans (map_zero _)
      exact (congrArg absVal h1).trans (congrArg absVal h0).symm
    · exact hP.view.isPushCoreView.absVal_QK_of_isMonomial_zpow f (hA _ (Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hf⟩, h0⟩)).1
  have h := FormalFlow.lt_mul_mul_of_radius_lt_mul hg.le hr hcap hc hs
  rwa [NNReal.mul_self_sqrt] at h

end Configuration

end

end Singularity.Charts
