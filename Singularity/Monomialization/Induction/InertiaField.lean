/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting
import Singularity.Monomialization.Valuation.Extension
import Singularity.Valuation.InertiaField

/-!
# The inertia group of a henselian subfield of the big field

Item (H11) of Proposition 14.1.4 of Volume 10 of the handbook, apart from the value group. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be a finite Galois extension of `E` with group `G`. The inertia group is `I = {σ ∈ G : |σ(a) - a| < 1 for all a ∈ O_N}`. This file shows that `I` is a normal subgroup of `G`. It also shows that its fixed field `T` has `[T : E] = [κ_T : κ_E]`, and that `κ_T` is the separable closure of `κ_E` in `κ_N`.

## Main results

* `absVal_algEquiv_le_one_iff`: for `E` henselian and `N/E` algebraic, every `E`-automorphism of `N` maps `O_N` onto `O_N`.
* `mem_inertiaGroup_iff_absVal`: the inertia group `Singularity.inertiaGroup E O_N` is the group `I` of the book.
* `inertiaGroup_normal`: `I` is a normal subgroup of `G`.
* `isSeparable_and_finrank_residueField_inertiaField_of_isHenselian`: the residue field `κ_T` of the inertia field `T = Singularity.inertiaField E O_N` is separable over `κ_E`, and `[κ_T : κ_E] = [T : E]`.
* `fieldRange_residueField_inertiaField_eq_separableClosure_of_isHenselian`: the image of `κ_T` in `κ_N` is the separable closure of `κ_E` in `κ_N`.

## Choices

`E` is a subfield of `Ω`, and `E` is henselian in the sense of `IsHenselian`, Definition 4.5.1, for the restriction of the valuation ring of `Ω`, as in `Singularity/Monomialization/OneVariable/Defect.lean`. The extension `N` is an `IntermediateField E Ω`. Its valuation ring `O_N` is the inverse image of the valuation ring of `Ω`. The inertia group and the inertia field are `Singularity.inertiaGroup` and `Singularity.inertiaField` of `Singularity/Valuation/InertiaField.lean`. The residue field `κ_N` is that of the valuation of `O_N`, and `κ_T` is identified with its image in `κ_N`. The definition of the inertia group asks that `σ` map `O_N` onto `O_N`. Over a henselian field every `σ` does, because `O_N` and its image under `σ` both extend the valuation ring of `E`. The residue fields are those of `Singularity.isSeparable_and_finrank_residueField_inertiaField`, the residue fields of the restrictions of the valuation of `O_N` to `E` and to `T`.

The book cites (H11) from Section 4.5 and [EP, Theorems 5.2.7 and 5.2.9]. The remaining part of (H11), the value group `|T^×| = |E^×|`, is not proved here.
-/

universe u

open IntermediateField IsLocalRing Module

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Let `O` be the inverse image of the valuation ring of `Ω` under a field map `f : N → Ω`. Then an element `y` of `N` has value less than `1` for the valuation of `O` if and only if `|f(y)| < 1`. -/
theorem valuation_comap_lt_one_iff {N : Type*} [Field N] (f : N →+* HahnSeries ℝ κ) (y : N) :
    (absVal.valuationSubring.comap f).valuation y < 1 ↔ absVal (f y) < 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
  rw [← one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)), ← map_inv₀, ← not_le,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
    Valuation.mem_valuationSubring_iff, map_inv₀, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hfy))]

/-- **Proposition 14.1.4 (H11)**, the step that every automorphism is an isometry on `O_N`. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be an algebraic extension of `E`. Then every `E`-automorphism `σ` of `N` maps `O_N` onto `O_N`: `|σ(x)| ≤ 1` if and only if `|x| ≤ 1`. The valuation rings `O_N` and `σ⁻¹(O_N)` of `N` both extend the valuation ring of `E`, and `E` is henselian, so they are equal. -/
theorem absVal_algEquiv_le_one_iff (E : IntermediateField k (HahnSeries ℝ κ))
    (hE : IsHenselian (absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))))
    (N : IntermediateField E (HahnSeries ℝ κ)) [Algebra.IsAlgebraic E N] (σ : N ≃ₐ[E] N)
    (x : N) : absVal (σ x : HahnSeries ℝ κ) ≤ 1 ↔ absVal (x : HahnSeries ℝ κ) ≤ 1 := by
  set V := absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))
  set W := absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))
  have hW : IsExtension V W := by
    ext c
    simp only [V, W, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  have hσ : IsExtension V (W.comap (σ : N →+* N)) := by
    ext c
    simp only [V, W, ValuationSubring.mem_comap, RingHom.coe_coe, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨W₀, -, h⟩ := hE N inferInstance
  have hWσ := (h _ hσ).trans (h _ hW).symm
  have := congrArg (x ∈ ·) hWσ
  simpa only [W, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, RingHom.coe_coe,
    IntermediateField.algebraMap_apply, eq_iff_iff] using this

/-- **Proposition 14.1.4 (H11)**, the inertia group. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be an algebraic extension of `E`. Then an `E`-automorphism `σ` of `N` is in the inertia group `Singularity.inertiaGroup E O_N` if and only if `|σ(a) - a| < 1` for all `a ∈ O_N`. So that inertia group is the group `I` of the book. -/
theorem mem_inertiaGroup_iff_absVal (E : IntermediateField k (HahnSeries ℝ κ))
    (hE : IsHenselian (absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))))
    (N : IntermediateField E (HahnSeries ℝ κ)) [Algebra.IsAlgebraic E N] (σ : N ≃ₐ[E] N) :
    σ ∈ inertiaGroup E (absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))) ↔
      ∀ a : N, absVal (a : HahnSeries ℝ κ) ≤ 1 →
        absVal ((σ a : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)) < 1 := by
  simp only [mem_inertiaGroup_iff, valuation_comap_lt_one_iff, ValuationSubring.mem_comap,
    Valuation.mem_valuationSubring_iff, map_sub, IntermediateField.algebraMap_apply]
  exact ⟨fun h => h.2, fun h => ⟨absVal_algEquiv_le_one_iff E hE N σ, h⟩⟩

/-- **Proposition 14.1.4 (H11)**, normality. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be an algebraic extension of `E`. Then the inertia group `I` is a normal subgroup of the group of `E`-automorphisms of `N`. For `σ ∈ I` and `τ` an `E`-automorphism, `τστ⁻¹(a) - a = τ(σ(b) - b)` with `b = τ⁻¹(a)`, and `τ` preserves the elements of absolute value less than `1`. -/
theorem inertiaGroup_normal (E : IntermediateField k (HahnSeries ℝ κ))
    (hE : IsHenselian (absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))))
    (N : IntermediateField E (HahnSeries ℝ κ)) [Algebra.IsAlgebraic E N] :
    (inertiaGroup E (absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ)))).Normal := by
  set W := absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))
  have hW : ∀ (τ : N ≃ₐ[E] N) (x : N), τ x ∈ W ↔ x ∈ W := fun τ x => by
    simp only [W, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      IntermediateField.algebraMap_apply]
    exact absVal_algEquiv_le_one_iff E hE N τ x
  refine ⟨fun σ hσ τ => ?_⟩
  rw [mem_inertiaGroup_iff] at hσ ⊢
  have hτ : ∀ x, τ (τ⁻¹ x) = x := fun x => by rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  refine ⟨fun x => hW _ x, fun x hx => ?_⟩
  have e : (τ * σ * τ⁻¹) x - x = τ (σ (τ⁻¹ x) - τ⁻¹ x) := by
    rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ]
  rw [e, valuation_apply_lt_one_iff E (hW τ)]
  exact hσ.2 _ ((hW _ _).2 hx)

/-- **Proposition 14.1.4 (H11)**, the degree of the inertia field. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be a finite Galois extension of `E`, with inertia field `T`. Then the residue field `κ_T` is separable over `κ_E`, and `[κ_T : κ_E] = [T : E]`. This is `Singularity.isSeparable_and_finrank_residueField_inertiaField`, whose hypothesis that every `E`-automorphism of `N` maps `O_N` into `O_N` holds by `absVal_algEquiv_le_one_iff`. -/
theorem isSeparable_and_finrank_residueField_inertiaField_of_isHenselian
    (E : IntermediateField k (HahnSeries ℝ κ))
    (hE : IsHenselian (absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))))
    (N : IntermediateField E (HahnSeries ℝ κ)) [FiniteDimensional E N] [IsGalois E N] :
    letI W := absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))
    Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap E N)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap (inertiaField E W) N)).valuationSubring) ∧
      finrank (ResidueField (W.valuation.comap (algebraMap E N)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap (inertiaField E W) N)).valuationSubring) =
        finrank E (inertiaField E W) :=
  isSeparable_and_finrank_residueField_inertiaField _ fun σ x hx => by
    simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      IntermediateField.algebraMap_apply] at hx ⊢
    exact (absVal_algEquiv_le_one_iff E hE N σ x).2 hx

/-- **Proposition 14.1.4 (H11)**, the residue field of the inertia field. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be a finite Galois extension of `E`, with inertia field `T`. Then the image of the residue field `κ_T` in `κ_N` is the separable closure of `κ_E` in `κ_N`. This is `Singularity.fieldRange_residueField_inertiaField_eq_separableClosure`, whose hypothesis that every `E`-automorphism of `N` maps `O_N` into `O_N` holds by `absVal_algEquiv_le_one_iff`. -/
theorem fieldRange_residueField_inertiaField_eq_separableClosure_of_isHenselian
    (E : IntermediateField k (HahnSeries ℝ κ))
    (hE : IsHenselian (absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))))
    (N : IntermediateField E (HahnSeries ℝ κ)) [FiniteDimensional E N] [IsGalois E N] :
    letI W := absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))
    (algebraMap
        (ResidueField (W.valuation.comap (algebraMap (inertiaField E W) N)).valuationSubring)
        (ResidueField W.valuation.valuationSubring)).fieldRange =
      (separableClosure (ResidueField (W.valuation.comap (algebraMap E N)).valuationSubring)
        (ResidueField W.valuation.valuationSubring)).toSubfield :=
  fieldRange_residueField_inertiaField_eq_separableClosure _ fun σ x hx => by
    simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      IntermediateField.algebraMap_apply] at hx ⊢
    exact (absVal_algEquiv_le_one_iff E hE N σ x).2 hx

end Singularity.Monomialization
