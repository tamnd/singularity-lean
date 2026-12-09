/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Norm.Transitivity
import Singularity.Monomialization.Valuation.RamificationCharacter

/-!
# Over the ramification field, value groups and residue fields grow by `p`-power parts only

This file proves two parts of Theorem 4.5.3 of Volume 10 of the handbook, the main theorem of ramification theory. Let `L / K` be a finite Galois extension, `w` a valuation of `L`, `K^V` its ramification field and `p` the characteristic exponent of the residue field `κ_w`. Then:

* the quotient `Γ_w / Γ_{K^V}` of the value group of `w` by the value group of its restriction to `K^V` is a `p`-group;
* the residue field `κ_w` is purely inseparable over the residue field of `K^V`.

The proof uses the norm `N` of `L / K^V`. Every `K^V`-automorphism `σ` of `L` lies in the ramification group `G^V`, so `w(σ x) = w(x)` for all `x`, and `σ a` has the residue of `a` for `a ∈ O_w`. With `N(x) = ∏ σ x` and `[L : K^V] = p ^ a`, this gives `w(N x) = w(x) ^ (p ^ a)` and, for `a ∈ O_w`, the residue of `N a` is the residue of `a` raised to `p ^ a`.

The arguments only use that every automorphism of `L` over the base lies in the ramification group, so they are stated for any finite Galois `L / F` with this property and then applied to `F = K^V`.

## Main results

* `Singularity.Monomialization.valuation_algebraMap_norm_of_forall_mem_ramificationGroup`: `w(N x) = w(x) ^ [L : F]`.
* `Singularity.Monomialization.residue_algebraMap_norm_of_forall_mem_ramificationGroup`: the residue of `N a` is the residue of `a` raised to `[L : F]`.
* `Singularity.Monomialization.mem_ramificationGroup_ramificationField`: every `K^V`-automorphism of `L` lies in the ramification group of `w` over `K^V`.
* `Singularity.Monomialization.isPGroup_valueGroup_quotient_ramificationField`: `Γ_w / Γ_{K^V}` is a `p`-group.
* `Singularity.Monomialization.isPurelyInseparable_residueField_ramificationField`: `κ_w` is purely inseparable over the residue field of `K^V`.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorem 5.3.3.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section Norm

variable {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L] {W : ValuationSubring L}

/-- An element of the ramification group `G^V` keeps the valuation: `w(σ a) = w(a)`, since `w(σ a - a) < w(a)`. -/
theorem valuation_apply_eq_of_mem_ramificationGroup {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ ramificationGroup F W) (a : L) : W.valuation (σ a) = W.valuation a := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
  · exact Valuation.map_eq_of_sub_lt _ (hσ a ha)

/-- An element of the ramification group `G^V` maps `O_w` into `O_w`. -/
theorem apply_mem_of_mem_ramificationGroup {σ : L ≃ₐ[F] L} (hσ : σ ∈ ramificationGroup F W)
    {a : L} (ha : a ∈ W) : σ a ∈ W := by
  rw [← W.valuation_le_one_iff, valuation_apply_eq_of_mem_ramificationGroup hσ]
  exact (W.valuation_le_one_iff a).2 ha

/-- An element of the ramification group `G^V` acts trivially on the residue field: `w(σ a - a) < w(a) ≤ 1` for `a ∈ O_w` nonzero. -/
theorem residue_apply_eq_of_mem_ramificationGroup {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ ramificationGroup F W) (a : W) :
    residue W ⟨σ a, apply_mem_of_mem_ramificationGroup hσ a.2⟩ = residue W a := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  show W.valuation (σ a - a) < 1
  by_cases ha : (a : L) = 0
  · rw [ha, map_zero, sub_zero, map_zero]
    exact zero_lt_one
  · exact (hσ a ha).trans_le ((W.valuation_le_one_iff _).2 a.2)

variable [FiniteDimensional F L] [IsGalois F L]

/-- **The norm raises values to the degree.** If every `F`-automorphism of `L` lies in `G^V`, then `w(N x) = w(x) ^ [L : F]`, since `N x = ∏ σ x` and each `σ x` has the value of `x`. -/
theorem valuation_algebraMap_norm_of_forall_mem_ramificationGroup
    (hF : ∀ σ : L ≃ₐ[F] L, σ ∈ ramificationGroup F W) (x : L) :
    W.valuation (algebraMap F L (Algebra.norm F x)) = W.valuation x ^ Module.finrank F L := by
  rw [Algebra.norm_eq_prod_automorphisms, map_prod,
    Finset.prod_congr rfl fun σ _ => valuation_apply_eq_of_mem_ramificationGroup (hF σ) x,
    Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

/-- If every `F`-automorphism of `L` lies in `G^V`, the norm maps `O_w` into `O_w`. -/
theorem algebraMap_norm_mem_of_forall_mem_ramificationGroup
    (hF : ∀ σ : L ≃ₐ[F] L, σ ∈ ramificationGroup F W) {a : L} (ha : a ∈ W) :
    algebraMap F L (Algebra.norm F a) ∈ W := by
  rw [← W.valuation_le_one_iff, valuation_algebraMap_norm_of_forall_mem_ramificationGroup hF]
  exact pow_le_one₀ zero_le ((W.valuation_le_one_iff a).2 ha)

/-- **The norm raises residues to the degree.** If every `F`-automorphism of `L` lies in `G^V`, then for `a ∈ O_w` the residue of `N a = ∏ σ a` is the residue of `a` raised to `[L : F]`, since each `σ a` has the residue of `a`. -/
theorem residue_algebraMap_norm_of_forall_mem_ramificationGroup
    (hF : ∀ σ : L ≃ₐ[F] L, σ ∈ ramificationGroup F W) (a : W)
    (h : algebraMap F L (Algebra.norm F (a : L)) ∈ W) :
    residue W ⟨_, h⟩ = residue W a ^ Module.finrank F L := by
  have hprod : (⟨_, h⟩ : W) =
      ∏ σ : L ≃ₐ[F] L, (⟨σ a, apply_mem_of_mem_ramificationGroup (hF σ) a.2⟩ : W) := by
    refine Subtype.ext ?_
    show algebraMap F L (Algebra.norm F (a : L)) = _
    rw [Algebra.norm_eq_prod_automorphisms]
    push_cast
    rfl
  rw [hprod, map_prod,
    Finset.prod_congr rfl fun σ _ => residue_apply_eq_of_mem_ramificationGroup (hF σ) a,
    Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

variable (p : ℕ) [ExpChar (ResidueField W) p]

/-- If every `F`-automorphism of `L` lies in `G^V`, then `[L : F]` is a power of `p`, since `G^V` is a `p`-group. -/
theorem exists_finrank_eq_pow_of_forall_mem_ramificationGroup
    (hF : ∀ σ : L ≃ₐ[F] L, σ ∈ ramificationGroup F W) : ∃ a : ℕ, Module.finrank F L = p ^ a := by
  have hP : IsPGroup p (L ≃ₐ[F] L) := fun g => by
    obtain ⟨k, hk⟩ := isPGroup_ramificationGroup (K := F) (W := W) p ⟨g, hF g⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  rw [← IsGalois.card_aut_eq_finrank]
  rcases expChar_is_prime_or_one (ResidueField W) p with hprime | rfl
  · have := Fact.mk hprime
    exact IsPGroup.iff_card.1 hP
  · refine ⟨0, ?_⟩
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, inferInstance⟩
    obtain ⟨i, hi⟩ := hP a
    obtain ⟨j, hj⟩ := hP b
    rw [one_pow, pow_one] at hi hj
    rw [hi, hj]

/-- **The value group grows by a `p`-group.** If every `F`-automorphism of `L` lies in `G^V`, then `Γ_w / Γ_F` is a `p`-group: for `x ∈ L^×`, `w(x) ^ [L : F] = w(N x)` lies in `Γ_F`, and `[L : F]` is a power of `p`. -/
theorem isPGroup_valueGroup_quotient_of_forall_mem_ramificationGroup
    (hF : ∀ σ : L ≃ₐ[F] L, σ ∈ ramificationGroup F W) :
    IsPGroup p (W.ValueGroupˣ ⧸ valueGroupImage F W) := by
  obtain ⟨a, ha⟩ := exists_finrank_eq_pow_of_forall_mem_ramificationGroup p hF
  intro g
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨x, rfl⟩ := unitsValuation_surjective W γ
  refine ⟨a, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← ha]
  refine mem_valueGroupImage W (Algebra.norm F (x : L)) _ ?_
  rw [Units.val_pow_eq_pow_val, valuation_algebraMap_norm_of_forall_mem_ramificationGroup hF]
  rfl

include p in
/-- **The residue field grows purely inseparably.** If every `F`-automorphism of `L` lies in `G^V`, then `κ_w` is purely inseparable over the residue field of `F`: for `a ∈ O_w`, the residue of `a` raised to `[L : F]` is the residue of `N a`, and `[L : F]` is a power of `p`. -/
theorem isPurelyInseparable_residueField_of_forall_mem_ramificationGroup
    (hF : ∀ σ : L ≃ₐ[F] L, σ ∈ ramificationGroup F W) :
    IsPurelyInseparable (residueImage F W) (ResidueField W) := by
  obtain ⟨a, ha⟩ := exists_finrank_eq_pow_of_forall_mem_ramificationGroup p hF
  rw [isPurelyInseparable_iff_pow_mem (residueImage F W) p]
  intro r
  obtain ⟨b, rfl⟩ := residue_surjective r
  have hb := algebraMap_norm_mem_of_forall_mem_ramificationGroup hF b.2
  obtain ⟨f, hf⟩ := exists_algebraMap_residueImage_eq W (Algebra.norm F (b : L)) hb
  exact ⟨a, f, by rw [hf, residue_algebraMap_norm_of_forall_mem_ramificationGroup hF b hb, ha]⟩

end Norm

section RamificationField

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {W : ValuationSubring L}

/-- **Over `K^V`, every automorphism is in the ramification group.** A `K^V`-automorphism `σ` of `L`, viewed over `K`, fixes `K^V`, the fixed field of `G^V`, so it lies in `G^V` by Galois correspondence. The condition defining the ramification group does not depend on the base field. -/
theorem mem_ramificationGroup_ramificationField (σ : L ≃ₐ[ramificationField K W] L) :
    σ ∈ ramificationGroup (ramificationField K W) W := by
  have h : σ.restrictScalars K ∈ ramificationGroup K W := by
    rw [← IntermediateField.fixingSubgroup_fixedField (ramificationGroup K W)]
    exact (mem_fixingSubgroup_iff (L ≃ₐ[K] L)).2 fun y hy => σ.commutes ⟨y, hy⟩
  exact fun a ha => h a ha

variable [IsGalois K L] (p : ℕ) [ExpChar (ResidueField W) p]

/-- **Theorem 4.5.3, the value group over `K^V`.** For `L / K` finite Galois, `Γ_w / Γ_{K^V}` is a `p`-group, where `p` is the characteristic exponent of `κ_w`. -/
theorem isPGroup_valueGroup_quotient_ramificationField :
    IsPGroup p (W.ValueGroupˣ ⧸ valueGroupImage (ramificationField K W) W) :=
  isPGroup_valueGroup_quotient_of_forall_mem_ramificationGroup p
    mem_ramificationGroup_ramificationField

include p in
/-- **Theorem 4.5.3, the residue field over `K^V`.** For `L / K` finite Galois, `κ_w` is purely inseparable over the residue field of `K^V`. -/
theorem isPurelyInseparable_residueField_ramificationField :
    IsPurelyInseparable (residueImage (ramificationField K W) W) (ResidueField W) :=
  isPurelyInseparable_residueField_of_forall_mem_ramificationGroup p
    mem_ramificationGroup_ramificationField

end RamificationField

end Singularity.Monomialization
