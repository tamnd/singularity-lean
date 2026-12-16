/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Embedding
import Singularity.Flows.Proof.Level.Isometric.TaylorMap
import Singularity.Flows.Proof.Model.InitialDefs
import Singularity.Flows.Terminal.HasseBound

/-!
# Taylor charts

Item F19 of the plan for Statement F (issue #1434), part 2. This file proves step 2 of the
initial model, `Singularity.Model.ExistsTaylorCharts`: for a state frame of `(K, v)`, an isometric
`k`-embedding `η : K → P` into a valued field and `c > 1`, there is a `c`-chart
`Θ : K → P[[X_0, ..., X_{n-1}]]` over `η`.

* The state frame makes `K` a function field over the perfect field `k`, with `v` trivial on `k`
  and with bounded derivations. So `(K, v)` embeds isometrically in an algebraically closed valued
  field (`Singularity.exists_isLargeValuedField_algHom`), and there `K` has a `√c`-near-orthogonal
  `p`-basis `τ` with `trdeg_k K = n` members whose Taylor map satisfies the Hasse bound
  `|D^(I) g| |τ|^I ≤ c^|I| |g|`
  (`Singularity.IsThick.exists_isNearOrthogonalPBasis_isTranscendenceBasis`).
* `Θ` is the Taylor map of `τ` followed by `η` on coefficients and by the rescaling
  `X_i ↦ η(τ_i) X_i`. So `Θ(τ_i) = η(τ_i) (1 + X_i)`, the constant terms of `Θ` are `η`, and the
  coefficient of `X^I` in `Θ(h)` is `η(D^(I) h) η(τ)^I`, of value at most `c^|I| |η(h)|`. It is a
  `k`-algebra map since `k` is perfect.
* A `k`-algebra map `Ψ` with constant terms `η` and `Θ` followed by the substitution
  `X_i ↦ Ψ(τ_i)/η(τ_i) - 1` both have constant terms `η` and agree on the `p`-basis `τ`, so they
  are equal (`Singularity.IsRingPBasis.ringHom_mvPowerSeries_ext`).

## Main definitions

* `Singularity.Model.taylorChart hτ η`: the Taylor map of the `p`-basis `τ` followed by `η` and
  the rescaling `X_i ↦ η(τ_i) X_i`.

## Main results

* `Singularity.Model.isTaylorChart_taylorChart`: under the Hasse bound with constant `c`, the map
  `taylorChart hτ η` is a `c`-chart.
* `Singularity.Model.existsTaylorCharts`: step 2 of the initial model holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

section Chart

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [Fact p.Prime] [CharP K p] {n : ℕ} {τ : Fin n → K}

/-- The Taylor map of the `p`-basis `τ` followed by `η` on coefficients and by the rescaling
`X_i ↦ η(τ_i) X_i`, as a ring map. -/
def taylorChartHom (hτ : IsRingPBasis p τ) (η : K →ₐ[k] P) : K →+* MvPowerSeries (Fin n) P :=
  (rescale fun i => η (τ i)).comp (hτ.taylorMap (η : K →+* P))

theorem coeff_taylorChartHom (hτ : IsRingPBasis p τ) (η : K →ₐ[k] P) (g : K)
    (u : Fin n →₀ ℕ) :
    coeff u (taylorChartHom hτ η g) =
      (∏ i, η (τ i) ^ u i) * η (coeff u (hτ.taylor g)) := by
  rw [taylorChartHom, RingHom.comp_apply, coeff_rescale, hτ.coeff_taylorMap,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

theorem constantCoeff_taylorChartHom (hτ : IsRingPBasis p τ) (η : K →ₐ[k] P) (g : K) :
    constantCoeff (taylorChartHom hτ η g) = η g := by
  rw [← coeff_zero_eq_constantCoeff_apply, taylorChartHom, RingHom.comp_apply, coeff_rescale,
    Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply,
    hτ.constantCoeff_taylorMap]
  rfl

theorem taylorChartHom_coord (hτ : IsRingPBasis p τ) (η : K →ₐ[k] P) (i : Fin n) :
    taylorChartHom hτ η (τ i) = C (η (τ i)) * (1 + X i) := by
  rw [taylorChartHom, RingHom.comp_apply, hτ.taylorMap_coord, rescale_eq_subst,
    subst_add (HasSubst.smul_X _), subst_C, subst_X (HasSubst.smul_X _), Pi.smul_apply',
    smul_eq_C_mul]
  simp only [RingHom.coe_coe]
  ring

variable [CharP k p] [PerfectRing k p]

/-- The Taylor map of the `p`-basis `τ` followed by `η` on coefficients and by the rescaling
`X_i ↦ η(τ_i) X_i`, as a `k`-algebra map. -/
def taylorChart (hτ : IsRingPBasis p τ) (η : K →ₐ[k] P) : K →ₐ[k] MvPowerSeries (Fin n) P :=
  have : CharP P p := (Algebra.charP_iff k P p).mp inferInstance
  have : ExpChar k p := .prime Fact.out
  { taylorChartHom hτ η with
    commutes' := fun a => by
      have h := map_eq_C_of_perfectRing (p := p) (η : K →+* P) (taylorChartHom hτ η)
        (constantCoeff_taylorChartHom hτ η) (algebraMap k K) a
      rw [MvPowerSeries.algebraMap_apply]
      simpa using h }

theorem taylorChart_apply (hτ : IsRingPBasis p τ) (η : K →ₐ[k] P) (g : K) :
    taylorChart hτ η g = taylorChartHom hτ η g :=
  rfl

/-- **The Taylor chart.** Let `τ` be a `p`-basis of `K` with nonzero members, and suppose the
Hasse bound `|η(D^(I) g)| |η(τ)|^I ≤ c^|I| |η(g)|` holds. Then the Taylor map of `τ` followed by
`η` and the rescaling `X_i ↦ η(τ_i) X_i` is a `c`-chart over `η` at `τ`. -/
theorem isTaylorChart_taylorChart (hτ : IsRingPBasis p τ) (η : K →ₐ[k] P)
    (w : Valuation P ℝ≥0) {c : ℝ≥0} (hτ0 : ∀ i, τ i ≠ 0)
    (hb : ∀ (g : K) (u : Fin n →₀ ℕ),
      w (η (coeff u (hτ.taylor g))) * ∏ i, w (η (τ i)) ^ u i ≤ c ^ u.degree * w (η g)) :
    IsTaylorChart w η c τ (taylorChart hτ η) := by
  have : CharP P p := (Algebra.charP_iff k P p).mp inferInstance
  have hη0 : ∀ i, η (τ i) ≠ 0 := fun i => (map_ne_zero η).2 (hτ0 i)
  refine ⟨hτ0, fun h => constantCoeff_taylorChartHom hτ η h, fun h u => ?_,
    fun i => taylorChartHom_coord hτ η i, fun Ψ hΨ h => ?_⟩
  · rw [taylorChart_apply, coeff_taylorChartHom, map_mul, map_prod, mul_comm]
    simpa only [map_pow] using hb h u
  · set a : Fin n → MvPowerSeries (Fin n) P := fun i => C (η (τ i))⁻¹ * Ψ (τ i) - 1 with ha_def
    have ha0 : ∀ i, constantCoeff (a i) = 0 := fun i => by
      rw [ha_def, map_sub, map_mul, constantCoeff_C, hΨ, map_one, inv_mul_cancel₀ (hη0 i),
        sub_self]
    have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
    have key : (Ψ : K →+* MvPowerSeries (Fin n) P) =
        (substAlgHom ha).toRingHom.comp (taylorChartHom hτ η) := by
      refine hτ.ringHom_mvPowerSeries_ext (fun g => ?_) fun i => ?_
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [substAlgHom_apply, constantCoeff_subst_of_constantCoeff_zero ha ha0,
          constantCoeff_taylorChartHom]
        exact hΨ g
      · have h1 : subst a (1 : MvPowerSeries (Fin n) P) = 1 := by
          rw [← coe_substAlgHom ha, map_one]
        have hCC : C (η (τ i)) * C (η (τ i))⁻¹ = (1 : MvPowerSeries (Fin n) P) := by
          rw [← map_mul, mul_inv_cancel₀ (hη0 i), map_one]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [substAlgHom_apply, taylorChartHom_coord, subst_mul ha, subst_add ha, subst_C, h1,
          subst_X ha, ha_def]
        linear_combination (-(Ψ (τ i))) * hCC
    have h2 := congrArg (fun f : K →+* MvPowerSeries (Fin n) P => f h) key
    simpa [taylorChart_apply, substAlgHom_apply] using h2

end Chart

/-- **Step 2 of the initial model.** For a state frame of `(K, v)`, an isometric `k`-embedding
`η : K → P` and `c > 1` there is a `c`-chart over `η`. -/
theorem existsTaylorCharts (k : Type u) [Field k] (p : ℕ) : ExistsTaylorCharts k p := by
  intro _ _ _ K _ _ _ v n t s ht P _ _ w η hη c hc
  have : ExpChar k p := .prime Fact.out
  have : PerfectField k := PerfectRing.toPerfectField k p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp ht.isFunctionField
  obtain ⟨Ω, _, _, w', hΩ, σ, hσ⟩ := exists_isLargeValuedField_algHom (k := k) p
    ht.isFunctionField.trdeg_le_aleph0 v ht.valuation_algebraMap
  have : IsAlgClosed Ω := hΩ.isAlgClosed
  have hc' : 1 < NNReal.sqrt c := by
    rw [← NNReal.sqrt_one]
    exact NNReal.sqrt_lt_sqrt.2 hc
  obtain ⟨m, τ, hτ, htr, -, -, hT⟩ :=
    ht.isThick.exists_isNearOrthogonalPBasis_isTranscendenceBasis (p := p) w'
      (σ : K →+* Ω) hσ hc'
  obtain rfl : m = n := by
    have h1 := ht.isTranscendenceBasis.lift_cardinalMk_eq_trdeg
    rw [htr] at h1
    simpa using h1.symm
  refine ⟨τ, taylorChart hτ.1.isRingPBasis η,
    isTaylorChart_taylorChart hτ.1.isRingPBasis η w (hτ.1.ne_zero) fun g u => ?_⟩
  have h := hT g u
  rw [pow_mul, NNReal.sq_sqrt] at h
  simpa only [hη] using h

end Model

end Singularity
