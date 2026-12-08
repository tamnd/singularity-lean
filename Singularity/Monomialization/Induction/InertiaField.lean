/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting
import Singularity.Monomialization.Valuation.Extension
import Singularity.Monomialization.Valuation.Fundamental
import Singularity.Valuation.InertiaField

/-!
# The inertia group of a henselian subfield of the big field

Item (H11) of Proposition 14.1.4 of Volume 10 of the handbook. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be a finite Galois extension of `E` with group `G`. The inertia group is `I = {σ ∈ G : |σ(a) - a| < 1 for all a ∈ O_N}`. This file shows that `I` is a normal subgroup of `G`. It also shows that its fixed field `T` has `|T^×| = |E^×|` and `[T : E] = [κ_T : κ_E]`, and that `κ_T` is the separable closure of `κ_E` in `κ_N`.

## Main results

* `absVal_algEquiv_le_one_iff`: for `E` henselian and `N/E` algebraic, every `E`-automorphism of `N` maps `O_N` onto `O_N`.
* `mem_inertiaGroup_iff_absVal`: the inertia group `Singularity.inertiaGroup E O_N` is the group `I` of the book.
* `inertiaGroup_normal`: `I` is a normal subgroup of `G`.
* `isSeparable_and_finrank_residueField_inertiaField_of_isHenselian`: the residue field `κ_T` of the inertia field `T = Singularity.inertiaField E O_N` is separable over `κ_E`, and `[κ_T : κ_E] = [T : E]`.
* `fieldRange_residueField_inertiaField_eq_separableClosure_of_isHenselian`: the image of `κ_T` in `κ_N` is the separable closure of `κ_E` in `κ_N`.
* `range_absVal_inertiaField_of_isHenselian`: `|T^×| = |E^×|`.
* `inertiaField_of_isHenselian`: item (H11), the four statements together.
* `exists_valuation_eq_of_finrank_residueField_eq`: for `M/K` finite with residue degree `[M : K]`, every value of `M` is a value of `K`.

## Choices

`E` is a subfield of `Ω`, and `E` is henselian in the sense of `IsHenselian`, Definition 4.5.1, for the restriction of the valuation ring of `Ω`, as in `Singularity/Monomialization/OneVariable/Defect.lean`. The extension `N` is an `IntermediateField E Ω`. Its valuation ring `O_N` is the inverse image of the valuation ring of `Ω`. The inertia group and the inertia field are `Singularity.inertiaGroup` and `Singularity.inertiaField` of `Singularity/Valuation/InertiaField.lean`. The residue field `κ_N` is that of the valuation of `O_N`, and `κ_T` is identified with its image in `κ_N`. The definition of the inertia group asks that `σ` map `O_N` onto `O_N`. Over a henselian field every `σ` does, because `O_N` and its image under `σ` both extend the valuation ring of `E`. The residue fields are those of `Singularity.isSeparable_and_finrank_residueField_inertiaField`, the residue fields of the restrictions of the valuation of `O_N` to `E` and to `T`.

The value group `|T^×|` is the set of the absolute values of the elements of `T`. Since `[κ_T : κ_E] = [T : E]`, the fundamental inequality `e f ≤ [T : E]` gives `e = 1`, so `|T^×| = |E^×|`.

The book cites (H11) from Section 4.5 and [EP, Theorems 5.2.7 and 5.2.9].
-/

universe u

open IntermediateField IsLocalRing Module

namespace Singularity.Monomialization

section ValueGroup

variable {K M L : Type*} [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L] [Algebra K L]
  [IsScalarTower K M L] [FiniteDimensional K M] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- **An extension of full residue degree adds no values.** Let `K ⊆ M ⊆ L` be fields with `M/K` finite, and let `v` be a valuation of `L`. If the residue field of the restriction of `v` to `M` has degree `[M : K]` over that of the restriction to `K`, then every value of `M` is a value of `K`. By the fundamental inequality `e f ≤ [M : K]` (`Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_injective`), the ramification index `e` is `1`. So `M^× = K^× O_M^×`. -/
theorem exists_valuation_eq_of_finrank_residueField_eq (v : Valuation L Γ)
    (hf : finrank (ResidueField (v.comap (algebraMap K L)).valuationSubring)
      (ResidueField (v.comap (algebraMap M L)).valuationSubring) = finrank K M) (t : M) :
    ∃ c : K, v (algebraMap M L t) = v (algebraMap K L c) := by
  set A := (v.comap (algebraMap K L)).valuationSubring
  set B := (v.comap (algebraMap M L)).valuationSubring
  have hF : ∀ (c : K) (hc : algebraMap K M c ∈ B), ∃ f : ResidueField A,
      algebraMap (ResidueField A) (ResidueField B) f = residue B ⟨algebraMap K M c, hc⟩ := by
    intro c hc
    have hc' : c ∈ A := by
      rw [Valuation.mem_valuationSubring_iff] at hc ⊢
      simpa only [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply] using hc
    exact ⟨residue A ⟨c, hc'⟩, rfl⟩
  have hle := ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_injective
    (K := K) (fun _ : Unit => B) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => rfl)
    (fun _ => valueGroupImage K B) (fun _ => mem_valueGroupImage B)
    (F := fun _ => ResidueField A) (fun _ => hF)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hle
  have hle' : Nat.card (B.ValueGroupˣ ⧸ valueGroupImage K B) * finrank K M ≤ 1 * finrank K M := by
    rw [one_mul]
    convert hle using 2
    exact hf.symm
  have he := ramificationIndex_pos K B
  have h1 : ramificationIndex K B = 1 := by
    rw [ramificationIndex_eq_card] at he ⊢
    have := Nat.le_of_mul_le_mul_right hle' (finrank_pos (R := K) (M := M))
    omega
  rw [ramificationIndex, Subgroup.index_eq_one] at h1
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨0, by simp⟩
  have hmem : Units.mk0 t ht ∈ B.unitGroup ⊔ (Units.map (algebraMap K M : K →* M)).range := by
    rw [h1]
    exact Subgroup.mem_top _
  obtain ⟨y, hy, z, ⟨c, rfl⟩, hyz⟩ := Subgroup.mem_sup.mp hmem
  refine ⟨c, ?_⟩
  have hv : B.valuation t = B.valuation (algebraMap K M c) := by
    rw [← Units.val_mk0 ht, ← hyz, Units.val_mul, map_mul, (B.mem_unitGroup_iff y).1 hy,
      one_mul]
    rfl
  simpa only [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply] using
    (Valuation.IsEquiv.eq_iff (Valuation.isEquiv_valuation_valuationSubring _)).2 hv

end ValueGroup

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

set_option synthInstance.maxHeartbeats 100000 in
/-- **Proposition 14.1.4 (H11)**, the value group of the inertia field. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be a finite Galois extension of `E`, with inertia field `T`. Then `|T^×| = |E^×|`: the absolute values of the elements of `T` are those of the elements of `E`. Since `[κ_T : κ_E] = [T : E]` (`isSeparable_and_finrank_residueField_inertiaField_of_isHenselian`), this is `exists_valuation_eq_of_finrank_residueField_eq`. -/
theorem range_absVal_inertiaField_of_isHenselian (E : IntermediateField k (HahnSeries ℝ κ))
    (hE : IsHenselian (absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))))
    (N : IntermediateField E (HahnSeries ℝ κ)) [FiniteDimensional E N] [IsGalois E N] :
    letI W := absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))
    Set.range (fun t : inertiaField E W => absVal ((t : N) : HahnSeries ℝ κ)) =
      Set.range (fun c : E => absVal (c : HahnSeries ℝ κ)) := by
  set W := absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))
  have hW : W = (absVal.comap (algebraMap N (HahnSeries ℝ κ))).valuationSubring := by
    ext x
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have key : ∀ x y : N, W.valuation x = W.valuation y →
      absVal (x : HahnSeries ℝ κ) = absVal (y : HahnSeries ℝ κ) := by
    intro x y h
    rw [hW] at h
    exact (Valuation.IsEquiv.eq_iff (Valuation.isEquiv_valuation_valuationSubring
      (absVal.comap (algebraMap N (HahnSeries ℝ κ))))).2 h
  ext r
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := exists_valuation_eq_of_finrank_residueField_eq (K := E)
      (M := inertiaField E W) W.valuation
      (isSeparable_and_finrank_residueField_inertiaField_of_isHenselian E hE N).2 t
    exact ⟨c, (key _ _ hc).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨algebraMap E N c, (inertiaField E W).algebraMap_mem c⟩, rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- **Proposition 14.1.4 (H11)**, the inertia field. Let `E ⊆ Ω` be henselian and let `N ⊆ Ω` be a finite Galois extension of `E` with group `G`. The inertia group `I = {σ ∈ G : |σ(a) - a| < 1 for all a ∈ O_N}` (`mem_inertiaGroup_iff_absVal`) is a normal subgroup of `G`. Its fixed field `T` has `|T^×| = |E^×|`, its residue field is the separable closure of `κ_E` in `κ_N`, and `[κ_T : κ_E] = [T : E]`. -/
theorem inertiaField_of_isHenselian (E : IntermediateField k (HahnSeries ℝ κ))
    (hE : IsHenselian (absVal.valuationSubring.comap (algebraMap E (HahnSeries ℝ κ))))
    (N : IntermediateField E (HahnSeries ℝ κ)) [FiniteDimensional E N] [IsGalois E N] :
    letI W := absVal.valuationSubring.comap (algebraMap N (HahnSeries ℝ κ))
    (inertiaGroup E W).Normal ∧
      Set.range (fun t : inertiaField E W => absVal ((t : N) : HahnSeries ℝ κ)) =
        Set.range (fun c : E => absVal (c : HahnSeries ℝ κ)) ∧
      (algebraMap
          (ResidueField (W.valuation.comap (algebraMap (inertiaField E W) N)).valuationSubring)
          (ResidueField W.valuation.valuationSubring)).fieldRange =
        (separableClosure (ResidueField (W.valuation.comap (algebraMap E N)).valuationSubring)
          (ResidueField W.valuation.valuationSubring)).toSubfield ∧
      finrank (ResidueField (W.valuation.comap (algebraMap E N)).valuationSubring)
          (ResidueField (W.valuation.comap (algebraMap (inertiaField E W) N)).valuationSubring) =
        finrank E (inertiaField E W) :=
  ⟨inertiaGroup_normal E hE N, range_absVal_inertiaField_of_isHenselian E hE N,
    fieldRange_residueField_inertiaField_eq_separableClosure_of_isHenselian E hE N,
    (isSeparable_and_finrank_residueField_inertiaField_of_isHenselian E hE N).2⟩

end Singularity.Monomialization
