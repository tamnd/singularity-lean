/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaExpansion
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.ThetaPushBall

/-!
# The push point of route Θ

This file is part of item Θ0-ii of route Θ for Statement C. The push of Θ4 starts from a Gauss
tuple `(u, s′, c)` of radii `(r, 1, …, 1)` over `L(a)` with `1 < ρ r`, and evaluates the chart
tower over the inclusion of `H(C′, a)` at the parameter `s′ / u`. That parameter is a Gauss tuple
of radius `r⁻¹ ≤ ρ`, so the tower applies: the value is a ball point of `H(C, a)` that fixes `a`.
When the tower has an expansion, the value does not shrink any element, so it is injective, and it
extends to the fraction field of `H(C, a)`, which contains `L(a)`.

## Main definitions

* `Charts.ChartTowerθ.pushPoint`: the tower over the inclusion of `H(C′, a)` at `s′ / u`.

## Main statements

* `Charts.ChartTowerθ.isGaussTuple_pushParam`: `s′ / u` is a Gauss tuple of radius `r⁻¹` over
  `L(a)`, and `r⁻¹ ≤ ρ`.
* `Charts.ChartTowerθ.isBallPoint_pushPoint`: the push point is a ball point of `H(C, a)` that
  fixes `a`.
* `Charts.ChartTowerθ.absVal_le_pushPoint`, `Charts.ChartTowerθ.injective_pushPoint`: with an
  expansion, `|f| ≤ |Q₀ f|`, so the push point is injective.
* `Charts.exists_lift_closure`: an injective ring map on a subring extends to the subfield it
  generates.
* `Charts.IsRegularLocalChart.adjoinTuple_le_closure_chartHenselSubring`: `L(a)` lies in the
  fraction field of `H(C, a)`.
* `Charts.ChartTowerθ.exists_pushField`: with an expansion, the push point extends to an embedding
  of `L(a)` into `Ω`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

section PushPoint

variable {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {e : ℕ}
  {ϑ : ℝ≥0} {Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ)}

/-- **The push point.** The chart tower over the inclusion of `H(C′, a)` at the parameter
`s′ / u`. At `u = 0` the parameter is `0`, since `s′ / 0 = 0`; consumers have `u ≠ 0` from the
Gauss hypothesis on `(u, s′, c)`. -/
noncomputable def ChartTowerθ.pushPoint (T : ChartTowerθ L a ϑ Θ) (s' : Fin e → Ω) (u : Ω) :
    chartHenselSubring T.H.C a →+* Ω :=
  T.eval (chartHenselSubring T.H.C' a).subtype fun i => s' i / u

/-- **The push parameter.** If `(u, s′, c)` is a Gauss tuple of radii `(r, 1, …, 1)` over `L(a)`
with `r > 0` and `1 < ρ r`, then `s′ / u` is a Gauss tuple of radius `r⁻¹` over `L(a)`, and
`r⁻¹ ≤ ρ`. -/
theorem ChartTowerθ.isGaussTuple_pushParam (T : ChartTowerθ L a ϑ Θ) {m : ℕ} {u : Ω}
    {s' : Fin e → Ω} {c : Fin m → Ω} {r : ℝ≥0} (hr : 0 < r)
    (h : IsGaussTuple (adjoinTuple L a)
      (Fin.cons (α := fun _ => Ω) u (Fin.append s' c)) (Fin.cons (α := fun _ => ℝ≥0) r 1))
    (hpush : 1 < T.ρ * r) :
    IsGaussTuple (adjoinTuple L a) (fun i => s' i / u) (fun _ => r⁻¹) ∧ r⁻¹ ≤ T.ρ := by
  refine ⟨?_, ?_⟩
  · have := (isGaussTuple_div hr h).comp (Fin.castAdd_injective e m)
    simpa [Function.comp_def, Fin.append_left] using this
  · calc r⁻¹ = r⁻¹ * 1 := (mul_one _).symm
      _ ≤ r⁻¹ * (T.ρ * r) := mul_le_mul_of_nonneg_left hpush.le zero_le
      _ = T.ρ := by rw [mul_comm T.ρ r, inv_mul_cancel_left₀ hr.ne']

/-- **The push point is a ball point.** When `|s′_i / u| ≤ ρ`, the push point is a ball point of
`H(C, a)` with bound `0` on `k`, and it fixes `a`. -/
theorem ChartTowerθ.isBallPoint_pushPoint (T : ChartTowerθ L a ϑ Θ) {u : Ω} {s' : Fin e → Ω}
    (hs : ∀ i, absVal (s' i / u) ≤ T.ρ) :
    IsBallPoint k (chartHenselSubring T.H.C a) T.H.C.z 0 (T.pushPoint s' u) ∧
      ∀ i (h : a i ∈ chartHenselSubring T.H.C a), T.pushPoint s' u ⟨a i, h⟩ = a i := by
  refine ⟨T.ballPoint _ (IsBallPoint.subtype (k := k) _ T.H.chart'.z_ne_zero 0) _ hs,
    fun i h => ?_⟩
  rw [ChartTowerθ.pushPoint,
    T.eval_a _ (T.H.chart'.toIsRegularLocalChart.isLocalContraction_subtype T.H.a_le) _ hs i h]
  rfl

/-- **The push point does not shrink.** If the tower has an expansion and `s′ / u` is a Gauss
tuple of radius `t ≤ ρ` over `L(a)`, then `|f| ≤ |Q₀ f|` on `H(C, a)`: the constant term of the
expansion of `f` has the absolute value of `f`. -/
theorem ChartTowerθ.absVal_le_pushPoint {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) {u : Ω}
    {s' : Fin e → Ω} {t : ℝ≥0}
    (hs : IsGaussTuple (adjoinTuple L a) (fun i => s' i / u) fun _ => t) (ht : t ≤ T.ρ)
    (f : chartHenselSubring T.H.C a) : absVal (f : Ω) ≤ absVal (T.pushPoint s' u f) := by
  obtain ⟨b, hb0, hle, -⟩ := T.absVal_eval_of_hasExpansion hT f hs ht
  simpa [ChartTowerθ.pushPoint, hb0] using hle 0

/-- **The push point is injective** when the tower has an expansion and `s′ / u` is a Gauss tuple
of radius `t ≤ ρ` over `L(a)`. -/
theorem ChartTowerθ.injective_pushPoint {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) {u : Ω}
    {s' : Fin e → Ω} {t : ℝ≥0}
    (hs : IsGaussTuple (adjoinTuple L a) (fun i => s' i / u) fun _ => t) (ht : t ≤ T.ρ) :
    Function.Injective (T.pushPoint s' u) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h := T.absVal_le_pushPoint hT hs ht f
  rw [hf, map_zero] at h
  exact Subtype.ext ((Valuation.zero_iff _).1 (le_antisymm h zero_le))

/-- An injective ring map on a subring `R` of a field extends to the subfield generated by `R`,
which is a fraction field of `R`. -/
theorem exists_lift_closure {F E : Type*} [Field F] [Field E] (R : Subring F)
    {φ : R →+* E} (hφ : Function.Injective φ) :
    ∃ ψ : Subfield.closure (R : Set F) →+* E,
      ∀ x : R, ψ ⟨x, Subfield.subset_closure x.2⟩ = φ x := by
  have hRK : ∀ x : R, (x : F) ∈ Subfield.closure (R : Set F) := fun x =>
    Subfield.subset_closure x.2
  let _ : Algebra R (Subfield.closure (R : Set F)) :=
    (R.subtype.codRestrict (Subfield.closure (R : Set F)) hRK).toAlgebra
  have : FaithfulSMul R (Subfield.closure (R : Set F)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y hxy =>
      Subtype.ext (congrArg Subtype.val hxy :)
  have : IsFractionRing R (Subfield.closure (R : Set F)) := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, w, hw, hyw⟩ := Subfield.mem_closure_iff.1 z.2
    rw [Subring.closure_eq] at hy hw
    exact ⟨⟨y, hy⟩, ⟨w, hw⟩, Subtype.ext hyw.symm⟩
  exact ⟨IsFractionRing.lift hφ, fun x => IsFractionRing.lift_algebraMap hφ x⟩

/-- `L(a)` lies in the fraction field of `H(C, a)` for a regular local chart `C` of `L`: `L` is the
fraction field of the affine model of `C`, and `a` lies in `H(C, a)`. -/
theorem IsRegularLocalChart.adjoinTuple_le_closure_chartHenselSubring {C : Chart k κ}
    (hC : IsRegularLocalChart L C) :
    (adjoinTuple L a).toSubfield ≤ Subfield.closure (chartHenselSubring C a : Set Ω) := by
  have hRK : ∀ x ∈ chartHenselSubring C a,
      x ∈ Subfield.closure (chartHenselSubring C a : Set Ω) := fun x hx =>
    Subfield.subset_closure hx
  have hring : ∀ x ∈ C.ring, x ∈ chartHenselSubring C a := fun x hx =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hx))
  rw [adjoinTuple, IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_le.2 ?_
  rintro _ (⟨c, rfl⟩ | hL | ⟨i, rfl⟩)
  · exact hRK _ (hring _ (C.ring.algebraMap_mem c))
  · obtain ⟨p, hp, q, hq, -, rfl⟩ := hC.model.2.2.1 _ hL
    exact Subfield.div_mem _ (hRK _ (hring _ (mem_localRing_of_mem hp)))
      (hRK _ (hring _ (mem_localRing_of_mem hq)))
  · exact hRK _ (le_hensClosure _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩)))

/-- **The push field.** If the tower has an expansion and `s′ / u` is a Gauss tuple of radius
`t ≤ ρ` over `L(a)`, the push point extends to an embedding `Q₁` of `L(a)` into `Ω`. The field
`L(a)` lies in the fraction field of `H(C, a)`, since `L` is the fraction field of the affine model
of `C` and `a` lies in `H(C, a)`; the injective push point lifts to that fraction field. -/
theorem ChartTowerθ.exists_pushField {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) {u : Ω}
    {s' : Fin e → Ω} {t : ℝ≥0}
    (hs : IsGaussTuple (adjoinTuple L a) (fun i => s' i / u) fun _ => t) (ht : t ≤ T.ρ) :
    ∃ Q₁ : adjoinTuple L a →+* Ω, Function.Injective Q₁ ∧
      ∀ (f : chartHenselSubring T.H.C a) (g : adjoinTuple L a), (f : Ω) = g →
        Q₁ g = T.pushPoint s' u f := by
  obtain ⟨ψ, hψ⟩ := exists_lift_closure _ (T.injective_pushPoint hT hs ht)
  have hK := T.H.chart.toIsRegularLocalChart.adjoinTuple_le_closure_chartHenselSubring (a := a)
  refine ⟨ψ.comp ((adjoinTuple L a).val.toRingHom.codRestrict _ fun x => hK x.2),
    RingHom.injective _, fun f g hfg => ?_⟩
  rw [RingHom.comp_apply, ← hψ f]
  exact congrArg ψ (Subtype.ext hfg.symm)

end PushPoint

end Singularity.Charts
