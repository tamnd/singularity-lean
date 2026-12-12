/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassChartRing
import Singularity.Frames.WallModelTransport

/-!
# Laurent polynomials regular on a chart

This file belongs to the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432).

Let `Ch` be a homogeneous chart of `D_y` and `B_j` a chart of a log blowup of `Ch`, which embeds into `F(t)` (`HomChart.chartField`). The Laurent polynomials whose image in `F(t)` comes from `B_j` form a subring `D''` of `F[t, t⁻¹]` (`HomChart.chartRegular`) with a map `D'' → B_j` (`HomChart.chartRegularMap`). It contains the graded chart ring `D'`, on which the map is `θ : D' → B_j`, and every other graded model `D₁` of `D_y`: an isomorphism `D₁_{y₁} ≅ D_y` that preserves fractions commutes with the maps to `F(t)` (`IsFracEquiv.toField_apply`). So `D''` compares `D'` with `D₁` inside `B_j`.

## Main definitions

* `Singularity.WallQuotient.HomChart.chartRegular`: the Laurent polynomials regular on `B_j`.
* `Singularity.WallQuotient.HomChart.chartRegularMap`: the map `D'' → B_j`.

## Main results

* `Singularity.WallQuotient.HomChart.chartRegularMap_inclusion`: on `D'` the map is `θ`.
* `Singularity.WallQuotient.HomChart.le_chartRegular`: every graded model of `D_y` lies in `D''`.
* `Singularity.WallQuotient.HomChart.chartPrime_eq_comap`: the prime `y'` of `D'` is the preimage of
  the prime of `B_j` under `D' ⊆ D'' → B_j`.
-/

open LaurentPolynomial IsLocalRing

namespace Singularity.WallQuotient

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
  {D₁ : Subring F[T;T⁻¹]} {y₁ : Ideal D₁} [y₁.IsPrime]
  {ψ : Localization.AtPrime y₁ ≃+* Localization.AtPrime y}

/-- **An isomorphism that preserves fractions commutes with the maps to `F(t)`.** -/
theorem IsFracEquiv.toField_apply (hψ : IsFracEquiv D₁ y₁ D y ψ) (z : Localization.AtPrime y₁) :
    toField D y (ψ z) = toField D₁ y₁ z := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y₁.primeCompl z
  obtain ⟨⟨a', s'⟩, h⟩ := IsLocalization.mk'_surjective y.primeCompl
    (ψ (IsLocalization.mk' (Localization.AtPrime y₁) a s))
  have hrel := congrArg (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹])) (hψ a s a' s' h.symm)
  rw [map_mul, map_mul] at hrel
  rw [← h]
  have e1 := congrArg (toField D₁ y₁) (IsLocalization.mk'_spec (Localization.AtPrime y₁) a s)
  have e2 := congrArg (toField D y) (IsLocalization.mk'_spec (Localization.AtPrime y) a' s')
  rw [map_mul, toField_algebraMap, toField_algebraMap] at e1 e2
  have hs : algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) ((s : D₁) : F[T;T⁻¹]) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (coe_ne_zero_of_notMem s.2)
  have hs' : algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) ((s' : D) : F[T;T⁻¹]) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (coe_ne_zero_of_notMem s'.2)
  refine mul_right_cancel₀ (mul_ne_zero hs hs') ?_
  linear_combination algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) ((s : D₁) : F[T;T⁻¹]) * e2 -
    algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) ((s' : D) : F[T;T⁻¹]) * e1 - hrel

namespace HomChart

open LogChart LogBlowup

variable {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π)

/-- On `Q`, `κ_a t^{deg a}` is the coefficient and the weight of the monomial `e^a`. -/
theorem monoPoly_coe (a : Ch.chart.monoid) : Ch.monoPoly a = C (Ch.coef a) * T (Ch.deg a) := by
  refine IsFractionRing.injective F[T;T⁻¹] (FractionRing F[T;T⁻¹]) ?_
  rw [← monoField_locMono, Ch.chart.locMono_coe, monoField_algebraMap, toField_mono]

theorem monoPoly_nsmul (N : ℕ) (c : Fin Ch.chart.rank → ℤ) :
    Ch.monoPoly (N • c) = Ch.monoPoly c ^ N := by
  induction N with
  | zero => rw [zero_smul, monoPoly_zero, pow_zero]
  | succ N ih => rw [succ_nsmul, monoPoly_add, ih, pow_succ]

variable {n : ℕ} (q : Fin n → Ch.chart.monoid) (j : Fin n)

/-- **The ring `D''` of Laurent polynomials regular on `B_j`**: those whose image in `F(t)` comes
from `B_j`. -/
noncomputable def chartRegular : Subring F[T;T⁻¹] :=
  (Ch.chartField q j).range.comap (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]))

theorem chartRing_le_chartRegular : Ch.chartRing q j ≤ Ch.chartRegular q j :=
  fun _ hx => Ch.algebraMap_mem_range_chartField q j hx

/-- **The map `D'' → B_j`.** -/
noncomputable def chartRegularMap : Ch.chartRegular q j →+* chartAlg Ch.chart q j :=
  (Ch.chartFieldEquiv q j).symm.toRingHom.comp
    (((algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹])).comp (Ch.chartRegular q j).subtype).codRestrict
      _ fun x => x.2)

theorem chartField_chartRegularMap (x : Ch.chartRegular q j) :
    Ch.chartField q j (Ch.chartRegularMap q j x) = algebraMap _ _ (x : F[T;T⁻¹]) :=
  congrArg Subtype.val ((Ch.chartFieldEquiv q j).apply_symm_apply _)

theorem chartRegularMap_eq {x : Ch.chartRegular q j} {r : chartAlg Ch.chart q j}
    (h : Ch.chartField q j r = algebraMap _ _ (x : F[T;T⁻¹])) : Ch.chartRegularMap q j x = r :=
  Ch.chartField_injective q j ((Ch.chartField_chartRegularMap q j x).trans h.symm)

/-- **On `D'` the map is `θ`.** -/
theorem chartRegularMap_inclusion (x : Ch.chartRing q j) :
    Ch.chartRegularMap q j (Subring.inclusion (Ch.chartRing_le_chartRegular q j) x) =
      Ch.chartRingMap q j x :=
  Ch.chartRegularMap_eq q j (Ch.chartField_chartRingMap q j x)

theorem chartRegularMap_of_mem {x : F[T;T⁻¹]} (hx : x ∈ D) (hxR : x ∈ Ch.chartRegular q j) :
    Ch.chartRegularMap q j ⟨x, hxR⟩ = algebraMap _ _ (algebraMap D _ ⟨x, hx⟩) :=
  Ch.chartRegularMap_eq q j (by rw [chartField_algebraMap, toField_algebraMap])

theorem chartRegularMap_monoPoly {c : Fin Ch.chart.rank → ℤ} (hc : c ∈ chartMonoid Ch.chart q j)
    (hcR : Ch.monoPoly c ∈ Ch.chartRegular q j) :
    Ch.chartRegularMap q j ⟨_, hcR⟩ = ⟨_, locMono_mem_monoAlg hc⟩ :=
  (Ch.chartRegularMap_inclusion q j ⟨_, Ch.monoPoly_mem q j hc⟩).trans
    (Ch.chartRingMap_monoPoly q j hc)

/-- **Every graded model of `D_y` is regular on `B_j`.** -/
theorem le_chartRegular (hψ : IsFracEquiv D₁ y₁ D y ψ) : D₁ ≤ Ch.chartRegular q j :=
  fun x hx => Subring.mem_comap.2 (RingHom.mem_range.2
    ⟨algebraMap (Localization.AtPrime y) _ (ψ (algebraMap D₁ _ ⟨x, hx⟩)), by
      rw [chartField_algebraMap, hψ.toField_apply, toField_algebraMap]⟩)

theorem chartRegularMap_of_le (hψ : IsFracEquiv D₁ y₁ D y ψ) {x : F[T;T⁻¹]} (hx : x ∈ D₁)
    (hxR : x ∈ Ch.chartRegular q j) :
    Ch.chartRegularMap q j ⟨x, hxR⟩ = algebraMap _ _ (ψ (algebraMap D₁ _ ⟨x, hx⟩)) :=
  Ch.chartRegularMap_eq q j (by rw [chartField_algebraMap, hψ.toField_apply, toField_algebraMap])

/-- **The prime `y'` of `D'` is the preimage of the prime of `B_j` under `D' ⊆ D'' → B_j`.** -/
theorem chartPrime_eq_comap {S : Type*} [CommRing S] [IsLocalRing S]
    (φ : chartAlg Ch.chart q j →+* S) :
    Ch.chartPrime q j ((maximalIdeal S).comap φ) = (maximalIdeal S).comap ((φ.comp
      (Ch.chartRegularMap q j)).comp (Subring.inclusion (Ch.chartRing_le_chartRegular q j))) := by
  rw [chartPrime, Ideal.comap_comap]
  congr 1
  exact RingHom.ext fun x => congrArg φ (Ch.chartRegularMap_inclusion q j x).symm

end HomChart

end Singularity.WallQuotient
