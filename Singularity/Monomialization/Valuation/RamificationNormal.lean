/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Ramification

/-!
# The inertia and ramification groups are normal

This file proves the group-theoretic part of the setting of Theorem 4.5.3 of Volume 10 of the handbook, the main theorem of ramification theory. Let `L / K` be an extension and `w` a valuation of `L`, with decomposition group `G^Z`, inertia group `G^T` and ramification group `G^V` (Definition 4.5.2).

* The inertia group `G^T` and the ramification group `G^V` are stable under conjugation by `G^Z`. An element `τ ∈ G^Z` maps `O_w` onto `O_w`, so it keeps the condition `w(x) > 0`, and `τ σ τ⁻¹ a - a = τ (σ b - b)` for `b = τ⁻¹ a`.
* If `v = w|_K` is henselian and `L / K` is algebraic, then `G^Z` is the whole group of `K`-automorphisms of `L`. For each `σ`, the valuation ring `σ O_w` is another extension of `O_v` to `L`, so it is `O_w`.

So over a henselian field, and for `L / K` finite Galois, `G^T` and `G^V` are normal subgroups of `Gal(L / K)`, and the inertia field `K^T` and the ramification field `K^V` are Galois over `K`. The book uses this in the proof of Theorem 4.5.3 [EP, Theorems 5.2.7 and 5.3.3].

## Main results

* `Singularity.Monomialization.mem_ramificationGroup_iff_div`: `σ ∈ G^V` if and only if `w(σ a / a - 1) > 0` for all `a ≠ 0`.
* `Singularity.Monomialization.conj_mem_inertiaGroup` and `Singularity.Monomialization.conj_mem_ramificationGroup`: `G^T` and `G^V` are stable under conjugation by `G^Z`.
* `Singularity.Monomialization.decompositionSubgroup_eq_top`: over a henselian field, `G^Z` is the whole group.
* `Singularity.Monomialization.inertiaGroup_normal_of_isHenselian` and `Singularity.Monomialization.ramificationGroup_normal_of_isHenselian`: over a henselian field, `G^T` and `G^V` are normal.
* `Singularity.Monomialization.isGalois_inertiaField` and `Singularity.Monomialization.isGalois_ramificationField`: over a henselian field and for `L / K` finite Galois, `K^T / K` and `K^V / K` are Galois.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005.
-/

open IsLocalRing
open scoped Pointwise

universe u v

namespace Singularity.Monomialization

section Conjugation

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- A valuation `w` has `w(y) > 0`, in multiplicative notation `W.valuation y < 1`, if and only if `y = 0` or `y⁻¹ ∉ O_w`. -/
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem (W : ValuationSubring L) (y : L) :
    W.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ W := by
  by_cases hy : y = 0
  · simp [hy]
  have hpos : 0 < W.valuation y := (Valuation.pos_iff _).mpr hy
  rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ hpos, not_le]
  simp [hy]

/-- An element `τ` of the decomposition group `G^Z` maps `O_w` onto `O_w`: `τ y ∈ O_w` if and only if `y ∈ O_w`. -/
theorem apply_mem_iff_of_mem_decompositionSubgroup {W : ValuationSubring L} {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ W.decompositionSubgroup K) (y : L) : τ y ∈ W ↔ y ∈ W := by
  have h : τ • W = W := MulAction.mem_stabilizer_iff.mp hτ
  have := ValuationSubring.smul_mem_pointwise_smul_iff (g := τ) (S := W) (x := y)
  rwa [h, AlgEquiv.smul_def] at this

/-- An element `τ` of the decomposition group `G^Z` keeps the condition `w(y) > 0`. -/
theorem valuation_apply_lt_one_iff {W : ValuationSubring L} {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ W.decompositionSubgroup K) (y : L) :
    W.valuation (τ y) < 1 ↔ W.valuation y < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem,
    ← map_inv₀ τ, apply_mem_iff_of_mem_decompositionSubgroup K hτ,
    map_eq_zero_iff _ τ.injective]

/-- The ramification group `G^V` in terms of ratios: `σ ∈ G^V` if and only if `w(σ a / a - 1) > 0` for all `a ≠ 0`. -/
theorem mem_ramificationGroup_iff_div {W : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup K W ↔ ∀ a : L, a ≠ 0 → W.valuation (σ a / a - 1) < 1 := by
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  have hpos : 0 < W.valuation a := (Valuation.pos_iff _).mpr ha
  rw [show σ a / a - 1 = (σ a - a) / a by field_simp, map_div₀, div_lt_one₀ hpos]

/-- The inertia group `G^T` is stable under conjugation by the decomposition group `G^Z`. -/
theorem conj_mem_inertiaGroup {W : ValuationSubring L} {τ σ : L ≃ₐ[K] L}
    (hτ : τ ∈ W.decompositionSubgroup K) (hσ : σ ∈ inertiaGroup K W) :
    τ * σ * τ⁻¹ ∈ inertiaGroup K W := by
  rw [mem_inertiaGroup_iff] at hσ ⊢
  refine ⟨mul_mem (mul_mem hτ hσ.1) (inv_mem hτ), fun a ha => ?_⟩
  have hb : τ⁻¹ a ∈ W := (apply_mem_iff_of_mem_decompositionSubgroup K (inv_mem hτ) a).mpr ha
  have h : (τ * σ * τ⁻¹) a - a = τ (σ (τ⁻¹ a) - τ⁻¹ a) := by
    rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]
  rw [h, valuation_apply_lt_one_iff K hτ]
  exact hσ.2 _ hb

/-- The ramification group `G^V` is stable under conjugation by the decomposition group `G^Z`. -/
theorem conj_mem_ramificationGroup {W : ValuationSubring L} {τ σ : L ≃ₐ[K] L}
    (hτ : τ ∈ W.decompositionSubgroup K) (hσ : σ ∈ ramificationGroup K W) :
    τ * σ * τ⁻¹ ∈ ramificationGroup K W := by
  rw [mem_ramificationGroup_iff_div] at hσ ⊢
  intro a ha
  have hb : τ⁻¹ a ≠ 0 := (map_ne_zero_iff _ (τ⁻¹).injective).mpr ha
  have h : (τ * σ * τ⁻¹) a / a - 1 = τ (σ (τ⁻¹ a) / τ⁻¹ a - 1) := by
    rw [map_sub, map_div₀, map_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]
  rw [h, valuation_apply_lt_one_iff K hτ]
  exact hσ _ hb

end Conjugation

section Henselian

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Over a henselian field, the decomposition group `G^Z` of an algebraic extension `L / K` is the whole group of `K`-automorphisms of `L`: for each `σ`, the valuation ring `σ O_w` is another extension of `O_v` to `L`, so it is `O_w`. -/
theorem decompositionSubgroup_eq_top [Algebra.IsAlgebraic K L] {V : ValuationSubring K}
    (hV : IsHenselian V) {W : ValuationSubring L} (hW : IsExtension V W) :
    W.decompositionSubgroup K = ⊤ := by
  refine eq_top_iff.mpr fun σ _ => MulAction.mem_stabilizer_iff.mpr ?_
  have hσW : IsExtension V (σ • W) := by
    show (σ • W).comap (algebraMap K L) = V
    refine (ValuationSubring.ext _ _ fun x => ?_).trans hW
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
  exact ExistsUnique.unique (hV L inferInstance) hσW hW

/-- Over a henselian field, the inertia group `G^T` of an algebraic extension is normal. -/
theorem inertiaGroup_normal_of_isHenselian [Algebra.IsAlgebraic K L]
    {V : ValuationSubring K} (hV : IsHenselian V) {W : ValuationSubring L} (hW : IsExtension V W) :
    (inertiaGroup K W).Normal :=
  ⟨fun _ hσ τ => conj_mem_inertiaGroup K
    ((decompositionSubgroup_eq_top hV hW).ge (Subgroup.mem_top τ)) hσ⟩

/-- Over a henselian field, the ramification group `G^V` of an algebraic extension is normal. -/
theorem ramificationGroup_normal_of_isHenselian [Algebra.IsAlgebraic K L]
    {V : ValuationSubring K} (hV : IsHenselian V) {W : ValuationSubring L} (hW : IsExtension V W) :
    (ramificationGroup K W).Normal :=
  ⟨fun _ hσ τ => conj_mem_ramificationGroup K
    ((decompositionSubgroup_eq_top hV hW).ge (Subgroup.mem_top τ)) hσ⟩

/-- Over a henselian field and for `L / K` finite Galois, the inertia field `K^T` is Galois over `K`. -/
theorem isGalois_inertiaField [FiniteDimensional K L] [IsGalois K L] {V : ValuationSubring K}
    (hV : IsHenselian V) {W : ValuationSubring L} (hW : IsExtension V W) :
    IsGalois K (inertiaField K W) :=
  have := inertiaGroup_normal_of_isHenselian hV hW
  IsGalois.of_fixedField_normal_subgroup _

/-- Over a henselian field and for `L / K` finite Galois, the ramification field `K^V` is Galois over `K`. -/
theorem isGalois_ramificationField [FiniteDimensional K L] [IsGalois K L]
    {V : ValuationSubring K} (hV : IsHenselian V) {W : ValuationSubring L}
    (hW : IsExtension V W) : IsGalois K (ramificationField K W) :=
  have := ramificationGroup_normal_of_isHenselian hV hW
  IsGalois.of_fixedField_normal_subgroup _

end Henselian

end Singularity.Monomialization
