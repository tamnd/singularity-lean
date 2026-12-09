/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Multiplicativity
import Singularity.Monomialization.Valuation.RamificationNorm

/-!
# The index of the ramification group in the inertia group is at most `e(K^V / K)`

This file proves a counting step of Theorem 4.5.3 of Volume 10 of the handbook, the main theorem of ramification theory. Let `L / K` be a finite Galois extension, `w` a valuation of `L` with inertia group `G^T`, ramification group `G^V` and ramification field `K^V`, and let `v'` be the restriction of `w` to `K^V`. Then

  `(G^T : G^V) ≤ e(v' / v)`.

The proof is the character argument of [EP, Theorem 5.3.3], with values in the residue field.

* For `σ ∈ G^T` and `z ∈ (K^V)^×`, the ratio `σ(z) / z` is a unit of `O_w`, and its residue `χ_σ(z)` is multiplicative in `z` and in `σ`. This gives a homomorphism `σ ↦ χ_σ` from `G^T` to the homomorphisms `(K^V)^× → κ_w^×`.
* `χ_σ` is trivial on the units of `O_{v'}` and on `K^×`, so it factors through the group `B = (K^V)^× / (O_{v'}^× K^×)` of order `e(v' / v)`.
* The kernel of `σ ↦ χ_σ` is `G^V`. If `χ_σ` is trivial, take `z ∈ L^×`. Since `Γ_w / Γ_{K^V}` is a `p`-group, `z ^ (p ^ k)` is a unit of `O_w` times an element of `K^V`, so `σ(z) / z` raised to `p ^ k` is a principal unit. There is no `p`-torsion modulo the principal units, so `σ(z) / z` is a principal unit, that is, `w(σ z - z) > w(z)`.
* Distinct homomorphisms `B → κ_w^×` are linearly independent over `κ_w` (Dedekind), so there are at most `|B|` of them.

## Main definitions

* `Singularity.Monomialization.residueRatio W σ hσ`: for `σ` in the decomposition group, the homomorphism `z ↦ residue of σ(z) / z` from `L^×` to `κ_w^×`.
* `Singularity.Monomialization.residueCharacter K W E`: the homomorphism from `G^T` to the homomorphisms `E^× → κ_w^×` for an intermediate field `E`.

## Main results

* `Singularity.Monomialization.natCard_le_of_injective_monoidHom`: a finite group `B` has at most `|B|` homomorphisms to the units of a field.
* `Singularity.Monomialization.ker_residueCharacter_ramificationField`: the kernel of the character on `K^V` is `G^V`.
* `Singularity.Monomialization.relIndex_ramificationGroup_le_ramificationIndex`: `(G^T : G^V) ≤ e(v' / v)`.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorem 5.3.3.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

/-- **Dedekind's bound.** A finite group `B` has at most `|B|` homomorphisms to the units of a field `κ`: distinct homomorphisms are linearly independent in the `κ`-vector space of functions `B → κ`, of dimension `|B|`. -/
theorem natCard_le_of_injective_monoidHom {ι B κ : Type*} [Group B] [Finite B] [Field κ] [Finite ι]
    (f : ι → (B →* κˣ)) (hf : Function.Injective f) : Nat.card ι ≤ Nat.card B := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite B
  have hli : LinearIndependent κ (fun i => ⇑((Units.coeHom κ).comp (f i))) :=
    (linearIndependent_monoidHom B κ).comp (fun i => (Units.coeHom κ).comp (f i)) fun i j h =>
      hf (MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun h x))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank.trans (Module.finrank_fintype_fun_eq_card κ).le

section Torsion

variable {L : Type v} [Field L] {W : ValuationSubring L} (p : ℕ) [ExpChar (ResidueField W) p]

/-- If `x` raised to `p ^ k` is a principal unit, then so is `x`. -/
theorem mem_principalUnitGroup_of_pow_expChar_pow_mem (x : Lˣ) :
    ∀ k : ℕ, x ^ p ^ k ∈ W.principalUnitGroup → x ∈ W.principalUnitGroup
  | 0, h => by rwa [pow_zero, pow_one] at h
  | k + 1, h => mem_principalUnitGroup_of_pow_expChar_pow_mem x k
      (mem_principalUnitGroup_of_pow_expChar_mem p _ (by rwa [← pow_mul, ← pow_succ]))

end Torsion

section ResidueRatio

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {W : ValuationSubring L}

/-- For `σ` in the decomposition group `G^Z`, the ratio `σ(z) / z` is a unit of `O_w`, since `w(σ z) = w(z)`. -/
theorem ratioHom_mem_unitGroup {σ : L ≃ₐ[K] L} (hσ : σ ∈ W.decompositionSubgroup K) (z : Lˣ) :
    ratioHom σ z ∈ W.unitGroup := by
  rw [ValuationSubring.mem_unitGroup_iff, val_ratioHom, map_div₀,
    valuation_apply_eq_of_mem_decompositionSubgroup hσ,
    div_self ((Valuation.ne_zero_iff _).2 z.ne_zero)]

omit [FiniteDimensional K L] in
/-- For `σ` in the inertia group `G^T` and a unit `u` of `O_w`, the ratio `σ(u) / u` is a principal unit, since `w(σ u - u) < 1 = w(u)`. -/
theorem ratioHom_mem_principalUnitGroup_of_mem_unitGroup {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ inertiaGroup K W) {u : Lˣ} (hu : u ∈ W.unitGroup) :
    ratioHom σ u ∈ W.principalUnitGroup := by
  rw [ratioHom_mem_principalUnitGroup_iff_valuation]
  have hu1 : W.valuation (u : L) = 1 := hu
  rw [hu1]
  exact ((mem_inertiaGroup_iff K).1 hσ).2 _ ((W.valuation_le_one_iff _).1 hu1.le)

variable (W) in
/-- **The residue of `σ(z) / z`.** For `σ` in the decomposition group, the homomorphism from `L^×` to `κ_w^×` sending `z` to the residue of the unit `σ(z) / z` of `O_w`. -/
noncomputable def residueRatio (σ : L ≃ₐ[K] L) (hσ : σ ∈ W.decompositionSubgroup K) :
    Lˣ →* (ResidueField W)ˣ :=
  W.unitGroupToResidueFieldUnits.comp ((ratioHom σ).codRestrict W.unitGroup (ratioHom_mem_unitGroup hσ))

/-- The residue of `σ(z) / z` is `1` if and only if `σ(z) / z` is a principal unit. -/
theorem residueRatio_eq_one_iff (σ : L ≃ₐ[K] L) (hσ : σ ∈ W.decompositionSubgroup K) (z : Lˣ) :
    residueRatio W σ hσ z = 1 ↔ ratioHom σ z ∈ W.principalUnitGroup := by
  change W.unitGroupToResidueFieldUnits _ = 1 ↔ _
  rw [← MonoidHom.mem_ker, ValuationSubring.ker_unitGroupToResidueFieldUnits, Subgroup.mem_comap]
  rfl

/-- **The residue ratio is multiplicative in `σ` on `G^T`.** By `ratioHom_mul`, `στ(z) / z` is `σ(τ z) / τ z` times `τ(z) / z`, and `σ(τ z) / τ z` and `σ(z) / z` differ by a principal unit. -/
theorem residueRatio_mul {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ inertiaGroup K W) (hτ : τ ∈ inertiaGroup K W)
    (hστ : σ * τ ∈ W.decompositionSubgroup K) (hσ' : σ ∈ W.decompositionSubgroup K)
    (hτ' : τ ∈ W.decompositionSubgroup K) (z : Lˣ) :
    residueRatio W (σ * τ) hστ z = residueRatio W σ hσ' z * residueRatio W τ hτ' z := by
  have h1 : residueRatio W (σ * τ) hστ z =
      residueRatio W σ hσ' (Units.map (τ : L →* L) z) * residueRatio W τ hτ' z := by
    simp only [residueRatio, MonoidHom.comp_apply, ← map_mul]
    congr 1
    exact Subtype.ext (ratioHom_mul σ τ z)
  have h2 : residueRatio W σ hσ' (Units.map (τ : L →* L) z) = residueRatio W σ hσ' z := by
    have h := (residueRatio_eq_one_iff σ hσ' ((Units.map (τ : L →* L) z)⁻¹ * z)).2
      (by rw [map_mul, map_inv]; exact ratioHom_inv_mul_mem_of_mem_inertiaGroup hσ hτ z)
    rwa [map_mul, map_inv, inv_mul_eq_one] at h
  rw [h1, h2]

variable (K W) in
/-- **The residue character of the inertia group on an intermediate field** ([EP, Theorem 5.3.3]). For an intermediate field `E` of `L / K`, the homomorphism from `G^T` to the homomorphisms `E^× → κ_w^×` sending `σ` to `z ↦ residue of σ(z) / z`. -/
noncomputable def residueCharacter (E : IntermediateField K L) :
    inertiaGroup K W →* (Eˣ →* (ResidueField W)ˣ) where
  toFun σ := (residueRatio W (σ : L ≃ₐ[K] L) (inertiaGroup_le_decompositionSubgroup K W σ.2)).comp
    (Units.map (algebraMap E L : E →* L))
  map_one' := by
    refine MonoidHom.ext fun z => ?_
    rw [MonoidHom.comp_apply, MonoidHom.one_apply, residueRatio_eq_one_iff, Subgroup.coe_one,
      ratioHom_one]
    exact one_mem _
  map_mul' σ τ := MonoidHom.ext fun z => residueRatio_mul σ.2 τ.2
    (inertiaGroup_le_decompositionSubgroup K W (σ * τ).2)
    (inertiaGroup_le_decompositionSubgroup K W σ.2)
    (inertiaGroup_le_decompositionSubgroup K W τ.2) _

theorem residueCharacter_apply (E : IntermediateField K L) (σ : inertiaGroup K W) (z : Eˣ) :
    residueCharacter K W E σ z = residueRatio W (σ : L ≃ₐ[K] L)
      (inertiaGroup_le_decompositionSubgroup K W σ.2) (Units.map (algebraMap E L : E →* L) z) :=
  rfl

/-- **The residue character factors through `E^× / (O_{v'}^× K^×)`.** For `σ ∈ G^T`, `χ_σ` is trivial on the units of the restriction `v'` of `w` to `E`, since `σ ∈ G^T`, and on `K^×`, since `σ` fixes `K`. -/
theorem le_ker_residueCharacter (E : IntermediateField K L) (σ : inertiaGroup K W) :
    (W.comap (algebraMap E L)).unitGroup ⊔ (Units.map (algebraMap K E : K →* E)).range ≤
      (residueCharacter K W E σ).ker := by
  refine sup_le (fun u hu => ?_) ?_
  · rw [MonoidHom.mem_ker, residueCharacter_apply, residueRatio_eq_one_iff]
    exact ratioHom_mem_principalUnitGroup_of_mem_unitGroup σ.2
      ((mem_unitGroup_comap_iff W (algebraMap E L) u).1 hu)
  · rintro _ ⟨c, rfl⟩
    rw [MonoidHom.mem_ker, residueCharacter_apply, residueRatio_eq_one_iff]
    convert one_mem W.principalUnitGroup
    refine Units.ext ?_
    rw [val_ratioHom, Units.val_one]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, ← IsScalarTower.algebraMap_apply,
      AlgEquiv.commutes]
    exact div_self ((map_ne_zero _).2 c.ne_zero)

/-- **The kernel of the residue character is `G^V`, given `p`-power roots.** Let `E` be an intermediate field such that each `z ∈ L^×` has a power `z ^ (p ^ k)` in `O_w^× E^×`. If `χ_σ` is trivial on `E^×`, then `σ(z) / z` is a principal unit for `z ∈ O_w^× E^×`, so `σ(z) / z` raised to `p ^ k` is a principal unit for every `z ∈ L^×`, and then so is `σ(z) / z`. -/
theorem mem_ramificationGroup_of_residueCharacter_eq_one (p : ℕ) [ExpChar (ResidueField W) p]
    (E : IntermediateField K L)
    (hE : ∀ z : Lˣ, ∃ k : ℕ, z ^ p ^ k ∈ W.unitGroup ⊔ (Units.map (algebraMap E L : E →* L)).range)
    (σ : inertiaGroup K W) (h : residueCharacter K W E σ = 1) :
    (σ : L ≃ₐ[K] L) ∈ ramificationGroup K W := by
  have hle : W.unitGroup ⊔ (Units.map (algebraMap E L : E →* L)).range ≤
      W.principalUnitGroup.comap (ratioHom (σ : L ≃ₐ[K] L)) := by
    refine sup_le (fun u hu => ratioHom_mem_principalUnitGroup_of_mem_unitGroup σ.2 hu) ?_
    rintro _ ⟨c, rfl⟩
    have hc : residueCharacter K W E σ c = 1 := by rw [h, MonoidHom.one_apply]
    rw [residueCharacter_apply, residueRatio_eq_one_iff] at hc
    exact hc
  intro a ha
  obtain ⟨k, hk⟩ := hE (Units.mk0 a ha)
  have h1 := hle hk
  rw [Subgroup.mem_comap, map_pow] at h1
  exact (ratioHom_mem_principalUnitGroup_iff_valuation _ (Units.mk0 a ha)).1
    (mem_principalUnitGroup_of_pow_expChar_pow_mem p _ k h1)

variable [IsGalois K L] (p : ℕ) [ExpChar (ResidueField W) p]

/-- **Every element of `L^×` has a `p`-power in `O_w^× (K^V)^×`.** Since `Γ_w / Γ_{K^V}` is a `p`-group, `w(z) ^ (p ^ k) = w(y)` for some `y ∈ O_w^× (K^V)^×`, and then `z ^ (p ^ k) / y` is a unit of `O_w`. -/
theorem exists_pow_mem_unitGroup_sup_ramificationField (z : Lˣ) :
    ∃ k : ℕ, z ^ p ^ k ∈ W.unitGroup ⊔
      (Units.map (algebraMap (ramificationField K W) L : ramificationField K W →* L)).range := by
  obtain ⟨k, hk⟩ := isPGroup_valueGroup_quotient_ramificationField (K := K) (W := W) p
    (QuotientGroup.mk (unitsValuation W z))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← map_pow] at hk
  obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.1 hk
  refine ⟨k, ?_⟩
  have hu : y⁻¹ * z ^ p ^ k ∈ W.unitGroup := by
    have h1 : unitsValuation W (y⁻¹ * z ^ p ^ k) = 1 := by
      rw [map_mul, map_inv, hyz, inv_mul_cancel]
    exact congrArg Units.val h1
  rw [← mul_inv_cancel_left y (z ^ p ^ k)]
  exact mul_mem hy (le_sup_left (a := W.unitGroup) hu)

include p in
/-- **The kernel of the residue character on `K^V` is `G^V`.** -/
theorem ker_residueCharacter_ramificationField :
    (residueCharacter K W (ramificationField K W)).ker =
      (ramificationGroup K W).subgroupOf (inertiaGroup K W) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  refine ⟨mem_ramificationGroup_of_residueCharacter_eq_one p _
    (exists_pow_mem_unitGroup_sup_ramificationField p) σ, fun hσ => ?_⟩
  refine MonoidHom.ext fun c => ?_
  rw [residueCharacter_apply, MonoidHom.one_apply, residueRatio_eq_one_iff,
    ratioHom_mem_principalUnitGroup_iff_valuation]
  exact hσ _ (Units.ne_zero _)

include p in
/-- **Theorem 4.5.3, `(G^T : G^V) ≤ e(K^V / K)`** ([EP, Theorem 5.3.3]). For `L / K` finite Galois, the index of the ramification group in the inertia group is at most the ramification index of the restriction `v'` of `w` to `K^V` over `K`. The residue character embeds `G^T / G^V` into the homomorphisms from `(K^V)^× / (O_{v'}^× K^×)` to `κ_w^×`, a group of order `e(v' / v)`, and there are at most `e(v' / v)` of these by Dedekind's bound. -/
theorem relIndex_ramificationGroup_le_ramificationIndex :
    (ramificationGroup K W).relIndex (inertiaGroup K W) ≤
      ramificationIndex K (W.comap (algebraMap (ramificationField K W) L)) := by
  set E := ramificationField K W
  set χ := residueCharacter K W E
  set H := (W.comap (algebraMap E L)).unitGroup ⊔ (Units.map (algebraMap K E : K →* E)).range
  have hfin : Finite (Eˣ ⧸ H) :=
    Nat.finite_of_card_ne_zero (ramificationIndex_pos K (W.comap (algebraMap E L))).ne'
  have : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have hle : ∀ f ∈ χ.range, H ≤ f.ker := by
    rintro _ ⟨σ, rfl⟩
    exact le_ker_residueCharacter E σ
  show ((ramificationGroup K W).subgroupOf (inertiaGroup K W)).index ≤ Nat.card (Eˣ ⧸ H)
  rw [← ker_residueCharacter_ramificationField p, Subgroup.index_ker]
  refine natCard_le_of_injective_monoidHom
    (fun f : χ.range => QuotientGroup.lift H f.1 (hle f.1 f.2)) fun f g hfg => ?_
  refine Subtype.ext (MonoidHom.ext fun c => ?_)
  simpa only [QuotientGroup.lift_mk] using DFunLike.congr_fun hfg (c : Eˣ ⧸ H)

end ResidueRatio

end Singularity.Monomialization
