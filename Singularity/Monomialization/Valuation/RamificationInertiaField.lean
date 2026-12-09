/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.RamificationResidueAut

/-!
# The inertia field and the ramification field

This file proves parts (c) and (d) of Theorem 4.5.3 of Volume 10 of the handbook. Let `(K, v)` be a henselian field with residue characteristic exponent `p`, let `L / K` be a finite Galois extension with group `G`, and let `w` be the extension of `v` to `L`, with inertia group `G^T`, ramification group `G^V`, inertia field `K^T` and ramification field `K^V`. The value groups `Γ_F` and the residue fields `κ_F` of the intermediate fields `F` are taken inside `Γ_w` and `κ_w`, as `valueGroupImage` and `residueImage`.

* (c) `K^T / K` is unramified: `Γ_{K^T} = Γ_v`, the residue field of `K^T` is the separable closure `κ_v^sep` of `κ_v` in `κ_w`, `[K^T : K] = [κ_v^sep : κ_v]`, and `d(K^T / K) = 1`.
* (d) the residue field of `K^V` is `κ_v^sep`, `Γ_{K^V}` consists of the `γ ∈ Γ_w` with `γ ^ n ∈ Γ_v` for some `n` prime to `p`, so that `Γ_{K^V} / Γ_v` is the prime to `p` part of `Γ_w / Γ_v`, `[K^V : K^T] = (Γ_{K^V} : Γ_v)`, `f(K^V / K^T) = 1` and `d(K^V / K^T) = 1`.

The proof is by counting. For `σ ∈ G^T` the residue character `z ↦ (σ(z) / z)‾` on `(K^V)^×` is trivial on `O_w^× (K^T)^×`, since `σ` fixes `K^T`. As in `Singularity.Monomialization.relIndex_ramificationGroup_le_ramificationIndex`, Dedekind's bound then gives `(G^T : G^V) ≤ (Γ_{K^V} : Γ_{K^T})`. The proof of `Singularity.Monomialization.ramificationTheory` gives `(G^T : G^V) = (Γ_{K^V} : Γ_v)`, so `(Γ_{K^T} : Γ_v) = 1` and `(Γ_{K^V} : Γ_{K^T}) = (G^T : G^V) = [K^V : K^T]`. The fundamental inequality for `K^V / K^T` then forces `f(K^V / K^T) = 1`, and the residue fields of `K^T` and `K^V` agree. The residue field of `K^V` is separable over `κ_v`, and `κ_w` is purely inseparable over it, so it is `κ_v^sep`.

## Main results

* `Singularity.Monomialization.relIndex_ramificationGroup_le_relIndex_inertiaField`: `(G^T : G^V) ≤ (Γ_{K^V} : Γ_{K^T})`.
* `Singularity.Monomialization.valueGroupImage_inertiaField`: Theorem 4.5.3(c), `Γ_{K^T} = Γ_v`.
* `Singularity.Monomialization.residueIntermediateField_inertiaField`: Theorem 4.5.3(c), the residue field of `K^T` is `κ_v^sep`.
* `Singularity.Monomialization.finrank_inertiaField_eq_finrank_separableClosure`: Theorem 4.5.3(c), `[K^T : K] = [κ_v^sep : κ_v]`.
* `Singularity.Monomialization.isDefectlessExtension_inertiaField`: Theorem 4.5.3(c), `d(K^T / K) = 1`.
* `Singularity.Monomialization.residueIntermediateField_ramificationField`: Theorem 4.5.3(d), the residue field of `K^V` is `κ_v^sep`.
* `Singularity.Monomialization.mem_valueGroupImage_ramificationField_iff`: Theorem 4.5.3(d), `Γ_{K^V} / Γ_v` is the prime to `p` part of `Γ_w / Γ_v`.
* `Singularity.Monomialization.relfinrank_inertiaField_ramificationField`: Theorem 4.5.3(d), `[K^V : K^T] = (Γ_{K^V} : Γ_v)`.
* `Singularity.Monomialization.isDefectlessExtension_ramificationField_inertiaField`: Theorem 4.5.3(d), `d(K^V / K^T) = 1`.

## References

* [EP] A. J. Engler and A. Prestel, *Valued fields*, 2005, Theorems 5.2.7, 5.2.9 and 5.3.3.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section General

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- A unit of `L` comes from a unit of an intermediate field `F` if and only if it lies in `F`. -/
theorem mem_range_unitsMap_iff (F : IntermediateField K L) (z : Lˣ) :
    z ∈ (Units.map (algebraMap F L : F →* L)).range ↔ (z : L) ∈ F := by
  constructor
  · rintro ⟨c, rfl⟩
    exact (c : F).2
  · intro h
    have h0 : (⟨z, h⟩ : F) ≠ 0 := fun h0 => z.ne_zero (congrArg Subtype.val h0)
    exact ⟨Units.mk0 _ h0, Units.ext rfl⟩

/-- `Γ_v ⊆ Γ_F` for an intermediate field `F`. -/
theorem valueGroupImage_le_valueGroupImage (W : ValuationSubring L) (F : IntermediateField K L) :
    valueGroupImage K W ≤ valueGroupImage F W := by
  refine Subgroup.map_mono (sup_le_sup_left ?_ _)
  rintro _ ⟨c, rfl⟩
  exact ⟨Units.map (algebraMap K F : K →* F) c,
    Units.ext (IsScalarTower.algebraMap_apply K F L c).symm⟩

/-- The value group `Γ_E` of an intermediate field `E` does not change when `E` is viewed as an intermediate field over a smaller intermediate field `F`. -/
theorem valueGroupImage_extendScalars {F E : IntermediateField K L} (h : F ≤ E)
    (W : ValuationSubring L) :
    valueGroupImage (IntermediateField.extendScalars h) W = valueGroupImage E W := by
  have hr : (Units.map (algebraMap (IntermediateField.extendScalars h) L :
      IntermediateField.extendScalars h →* L)).range = (Units.map (algebraMap E L : E →* L)).range := by
    ext z
    rw [mem_range_unitsMap_iff, mem_range_unitsMap_iff]
    rfl
  rw [valueGroupImage, valueGroupImage, hr]

/-- The residue field `κ_E` of an intermediate field `E` does not change when `E` is viewed as an intermediate field over a smaller intermediate field `F`. -/
theorem residueImage_extendScalars {F E : IntermediateField K L} (h : F ≤ E)
    (W : ValuationSubring L) :
    residueImage (IntermediateField.extendScalars h) W = residueImage E W := by
  have hr : Set.range (algebraMap (IntermediateField.extendScalars h) L) =
      Set.range (algebraMap E L) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨c, c.2⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨c, c.2⟩, rfl⟩
  rw [residueImage, residueImage, hr]

/-- The value map on the units of an intermediate field `F` has image `Γ_F`. -/
theorem range_unitsValuation_comp (W : ValuationSubring L) (F : IntermediateField K L) :
    ((unitsValuation W).comp (Units.map (algebraMap F L : F →* L))).range =
      valueGroupImage F W := by
  rw [MonoidHom.range_comp]
  refine le_antisymm (Subgroup.map_mono le_sup_right) fun γ hγ => ?_
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hγ
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hy
  have ha' : unitsValuation W a = 1 := by
    rw [ValuationSubring.mem_unitGroup_iff] at ha
    exact Units.ext ha
  exact Subgroup.mem_map.2 ⟨b, hb, by rw [map_mul, ha', one_mul]⟩

variable [FiniteDimensional K L] {W : ValuationSubring L}

/-- **The residue character of `σ ∈ G^T` is trivial on `O_w^× (K^T)^×`**: on units of `O_w` since `σ ∈ G^T`, and on `(K^T)^×` since `σ` fixes `K^T`. -/
theorem residueRatio_eq_one_of_mem_sup_inertiaField {σ : L ≃ₐ[K] L} (hσ : σ ∈ inertiaGroup K W)
    {z : Lˣ} (hz : z ∈ W.unitGroup ⊔ (Units.map (algebraMap (inertiaField K W) L :
      inertiaField K W →* L)).range) :
    residueRatio W σ (inertiaGroup_le_decompositionSubgroup K W hσ) z = 1 := by
  set hσ' := inertiaGroup_le_decompositionSubgroup K W hσ
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hz
  have h1 : residueRatio W σ hσ' a = 1 :=
    (residueRatio_eq_one_iff σ hσ' a).2 (ratioHom_mem_principalUnitGroup_of_mem_unitGroup hσ ha)
  have h2 : residueRatio W σ hσ' b = 1 := by
    rw [residueRatio_eq_one_iff]
    have hbT : ((b : Lˣ) : L) ∈ IntermediateField.fixedField (inertiaGroup K W) :=
      (mem_range_unitsMap_iff _ b).1 hb
    rw [IntermediateField.mem_fixedField_iff] at hbT
    have hb' : σ (b : L) = b := hbT σ hσ
    convert one_mem W.principalUnitGroup
    refine Units.ext ?_
    rw [val_ratioHom, Units.val_one, hb']
    exact div_self b.ne_zero
  rw [map_mul, h1, h2, one_mul]

variable [IsGalois K L]

variable (K W) in
/-- `[K^V : K] = (G : G^V) = (G^T : G^V) (G : G^T)`. -/
theorem finrank_ramificationField_eq :
    Module.finrank K (ramificationField K W) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) * (inertiaGroup K W).index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, ramificationField,
    IntermediateField.fixingSubgroup_fixedField,
    Subgroup.relIndex_mul_index (ramificationGroup_le_inertiaGroup K W)]

variable (K W) in
/-- `[K^T : K] = (G : G^T)`. -/
theorem finrank_inertiaField : Module.finrank K (inertiaField K W) = (inertiaGroup K W).index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, inertiaField,
    IntermediateField.fixingSubgroup_fixedField]

variable (p : ℕ) [ExpChar (ResidueField W) p]

include p in
/-- **Theorem 4.5.3, `(G^T : G^V) ≤ (Γ_{K^V} : Γ_{K^T})`** ([EP, Theorem 5.3.3]). For `L / K` finite Galois, the residue character embeds `G^T / G^V` into the homomorphisms from `(K^V)^×` to `κ_w^×` that are trivial on the elements with value in `Γ_{K^T}`. These form a group dual to `Γ_{K^V} / Γ_{K^T}`, and Dedekind's bound applies. -/
theorem relIndex_ramificationGroup_le_relIndex_inertiaField :
    (ramificationGroup K W).relIndex (inertiaGroup K W) ≤
      (valueGroupImage (inertiaField K W) W).relIndex
        (valueGroupImage (ramificationField K W) W) := by
  set E := ramificationField K W
  set T := inertiaField K W
  set χ := residueCharacter K W E
  set φ := (unitsValuation W).comp (Units.map (algebraMap E L : E →* L))
  set H := (valueGroupImage T W).comap φ
  have hidx : H.index = (valueGroupImage T W).relIndex (valueGroupImage E W) := by
    rw [Subgroup.index_comap, range_unitsValuation_comp]
  have hne : H.index ≠ 0 := by
    rw [hidx]
    refine ne_zero_of_dvd_ne_zero ?_
      (Subgroup.relIndex_dvd_of_le_left (valueGroupImage E W) (valueGroupImage_le_valueGroupImage W T))
    rw [relIndex_valueGroupImage]
    exact (ramificationIndex_pos K _).ne'
  have hfin : Finite (Eˣ ⧸ H) := Nat.finite_of_card_ne_zero hne
  have : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have hle : ∀ f ∈ χ.range, H ≤ f.ker := by
    rintro _ ⟨σ, rfl⟩ z hz
    obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hz)
    have hyz' : unitsValuation W y = unitsValuation W (Units.map (algebraMap E L : E →* L) z) :=
      hyz
    rw [MonoidHom.mem_ker, residueCharacter_apply]
    refine residueRatio_eq_one_of_mem_sup_inertiaField σ.2 ?_
    have hu : y⁻¹ * Units.map (algebraMap E L : E →* L) z ∈ W.unitGroup := by
      have h1 : unitsValuation W (y⁻¹ * Units.map (algebraMap E L : E →* L) z) = 1 := by
        rw [map_mul, map_inv, hyz', inv_mul_cancel]
      exact congrArg Units.val h1
    rw [← mul_inv_cancel_left y (Units.map (algebraMap E L : E →* L) z)]
    exact mul_mem hy (le_sup_left (a := W.unitGroup) hu)
  show ((ramificationGroup K W).subgroupOf (inertiaGroup K W)).index ≤ _
  rw [← ker_residueCharacter_ramificationField p, Subgroup.index_ker, ← hidx,
    Subgroup.index_eq_card]
  refine natCard_le_of_injective_monoidHom
    (fun f : χ.range => QuotientGroup.lift H f.1 (hle f.1 f.2)) fun f g hfg => ?_
  refine Subtype.ext (MonoidHom.ext fun c => ?_)
  simpa only [QuotientGroup.lift_mk] using DFunLike.congr_fun hfg (c : Eˣ ⧸ H)

end General

section Henselian

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {V : ValuationSubring K} {W : ValuationSubring L} (hV : IsHenselian V) (hW : IsExtension V W)
  (p : ℕ) [ExpChar (ResidueField W) p]

include hV hW p

/-- **The counting behind Theorem 4.5.3(c) and (d).** Over a henselian field and for `L / K` finite Galois: `(Γ_{K^T} : Γ_v) = 1`, `(Γ_{K^V} : Γ_{K^T}) = (G^T : G^V)`, `(Γ_{K^V} : Γ_v) = (G^T : G^V)`, and `f(K^V / K) = (G : G^T)`. -/
theorem relIndex_valueGroupImage_inertiaField_eq_one_and :
    (valueGroupImage K W).relIndex (valueGroupImage (inertiaField K W) W) = 1 ∧
    (valueGroupImage (inertiaField K W) W).relIndex (valueGroupImage (ramificationField K W) W) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) ∧
    (valueGroupImage K W).relIndex (valueGroupImage (ramificationField K W) W) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) ∧
    inertiaDegree K (W.comap (algebraMap (ramificationField K W) L)) = (inertiaGroup K W).index := by
  have hdeg := finrank_ramificationField_eq K W
  set T := inertiaField K W
  set F := ramificationField K W
  set W' := W.comap (algebraMap F L)
  have hKT := valueGroupImage_le_valueGroupImage W T
  have hTF : valueGroupImage T W ≤ valueGroupImage F W := by
    have h := valueGroupImage_le_valueGroupImage W
      (IntermediateField.extendScalars (inertiaField_le_ramificationField K W))
    rwa [valueGroupImage_extendScalars] at h
  have h1 := relIndex_ramificationGroup_le_ramificationIndex (K := K) (W := W) p
  have h1' := relIndex_ramificationGroup_le_relIndex_inertiaField (K := K) (W := W) p
  have h2 := index_inertiaGroup_eq_finSepDegree hV hW p
  have h3 := finSepDegree_le_inertiaDegree (W := W) F
  have h4 := ramificationIndex_mul_inertiaDegree_le_finrank K W'
  have he := ramificationIndex_pos K W'
  have hf := inertiaDegree_pos K W'
  have hab := Subgroup.relIndex_mul_relIndex _ _ _ hKT hTF
  rw [relIndex_valueGroupImage W F] at hab
  set r := (ramificationGroup K W).relIndex (inertiaGroup K W)
  set t := (inertiaGroup K W).index
  set e := ramificationIndex K W'
  set f := inertiaDegree K W'
  set a := (valueGroupImage K W).relIndex (valueGroupImage T W)
  set b := (valueGroupImage T W).relIndex (valueGroupImage F W)
  have hc : r * t ≤ e * t := Nat.mul_le_mul_right t h1
  have hd : e * t ≤ e * f := by
    rw [h2]
    exact Nat.mul_le_mul_left e h3
  have hef : e * f ≤ r * t := h4.trans hdeg.le
  have htf : t = f := Nat.eq_of_mul_eq_mul_left he (le_antisymm hd (hef.trans hc))
  have ht0 : 0 < t := by
    rw [htf]
    exact hf
  have hr : r = e := Nat.eq_of_mul_eq_mul_right ht0 (le_antisymm hc (by
    calc e * t = e * f := by rw [htf]
      _ ≤ r * t := hef))
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hab
    exact he.ne hab
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hab
    exact he.ne hab
  have ha1 : a ≤ 1 := Nat.le_of_mul_le_mul_right (by rw [one_mul, hab, ← hr]; exact h1') hb0
  have ha : a = 1 := by omega
  refine ⟨ha, ?_, ?_, htf.symm⟩
  · rw [hr, ← hab, ha, one_mul]
  · rw [relIndex_valueGroupImage W F, hr]

/-- **Theorem 4.5.3(c), `Γ_{K^T} = Γ_v`** ([EP, Theorem 5.2.7]). Over a henselian field and for `L / K` finite Galois, the inertia field has the same value group as `K`. -/
theorem valueGroupImage_inertiaField : valueGroupImage (inertiaField K W) W = valueGroupImage K W :=
  le_antisymm (Subgroup.relIndex_eq_one.1 (relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p).1)
    (valueGroupImage_le_valueGroupImage W _)

/-- **Theorem 4.5.3(c), `e(K^T / K) = 1`.** -/
theorem ramificationIndex_inertiaField :
    ramificationIndex K (W.comap (algebraMap (inertiaField K W) L)) = 1 := by
  rw [← relIndex_valueGroupImage]
  exact (relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p).1

/-- **Theorem 4.5.3(d), the counting for `K^V / K^T`.** Over a henselian field and for `L / K` finite Galois, `[K^V : K^T] = (G^T : G^V) = e(K^V / K^T)` and `f(K^V / K^T) = 1`. Here `K^V` is viewed as an intermediate field of `L / K^T`. -/
theorem finrank_ramificationField_inertiaField_and :
    Module.finrank (inertiaField K W)
        (IntermediateField.extendScalars (inertiaField_le_ramificationField K W)) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) ∧
    ramificationIndex (inertiaField K W) (W.comap (algebraMap
        (IntermediateField.extendScalars (inertiaField_le_ramificationField K W)) L)) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) ∧
    inertiaDegree (inertiaField K W) (W.comap (algebraMap
        (IntermediateField.extendScalars (inertiaField_le_ramificationField K W)) L)) = 1 := by
  set T := inertiaField K W
  set h := inertiaField_le_ramificationField K W
  set E' := IntermediateField.extendScalars h
  have : FiniteDimensional T L := Module.Finite.right K T L
  have hcounts := relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p
  have ht0 : 0 < (inertiaGroup K W).index := by
    rw [← hcounts.2.2.2]
    exact inertiaDegree_pos K _
  have hdeg : Module.finrank T E' = (ramificationGroup K W).relIndex (inertiaGroup K W) := by
    have h1 := IntermediateField.finrank_bot_mul_relfinrank h
    rw [IntermediateField.relfinrank_eq_finrank_of_le h, finrank_inertiaField,
      finrank_ramificationField_eq, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_right ht0 h1
  have he : ramificationIndex T (W.comap (algebraMap E' L)) =
      (ramificationGroup K W).relIndex (inertiaGroup K W) := by
    rw [← relIndex_valueGroupImage W E', valueGroupImage_extendScalars, hcounts.2.1]
  have hfund := ramificationIndex_mul_inertiaDegree_le_finrank T (W.comap (algebraMap E' L))
  have he0 := ramificationIndex_pos T (W.comap (algebraMap E' L))
  have hf0 := inertiaDegree_pos T (W.comap (algebraMap E' L))
  rw [hdeg, ← he] at hfund
  refine ⟨hdeg, he, le_antisymm ?_ hf0⟩
  exact Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact hfund) he0

/-- **Theorem 4.5.3(c) and (d): `K^T` and `K^V` have the same residue field.** -/
theorem residueImage_inertiaField :
    residueImage (inertiaField K W) W = residueImage (ramificationField K W) W := by
  set T := inertiaField K W
  set h := inertiaField_le_ramificationField K W
  set E' := IntermediateField.extendScalars h
  have hf := (finrank_ramificationField_inertiaField_and hV hW p).2.2
  rw [← finrank_residueIntermediateField, IntermediateField.finrank_eq_one_iff] at hf
  refine le_antisymm ?_ fun x hx => ?_
  · rw [← residueImage_extendScalars h W]
    exact residueImage_le_residueImage T W E'
  · have hx' : x ∈ residueIntermediateField T W E' := by
      rw [mem_residueIntermediateField, residueImage_extendScalars]
      exact hx
    rw [hf] at hx'
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx'
    exact y.2

/-- **Theorem 4.5.3(d), the residue field of `K^V` is `κ_v^sep`** ([EP, Theorem 5.2.7]). Over a henselian field and for `L / K` finite Galois, the residue field of the ramification field is the separable closure of `κ_v` in `κ_w`. -/
theorem residueIntermediateField_ramificationField :
    residueIntermediateField K W (ramificationField K W) =
      separableClosure (residueImage K W) (ResidueField W) := by
  set F := ramificationField K W
  set E := residueIntermediateField K W F
  have hsep : ∀ x ∈ residueImage F W, IsSeparable (residueImage K W) x :=
    isSeparable_of_finSepDegree_eq_inertiaDegree F (by
      rw [← index_inertiaGroup_eq_finSepDegree hV hW p,
        (relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p).2.2.2])
  have hpi := isPurelyInseparable_residueField_ramificationField (K := K) (W := W) p
  have := (algebraMap (residueImage F W) (ResidueField W)).expChar
    (algebraMap (residueImage F W) (ResidueField W)).injective p
  have := (algebraMap E (ResidueField W)).expChar (algebraMap E (ResidueField W)).injective p
  have hpi' : IsPurelyInseparable E (ResidueField W) := by
    rw [isPurelyInseparable_iff_pow_mem _ p] at hpi
    rw [isPurelyInseparable_iff_pow_mem _ p]
    intro x
    obtain ⟨n, y, hy⟩ := hpi x
    exact ⟨n, ⟨y.1, (mem_residueIntermediateField _ _).2 y.2⟩, hy⟩
  exact le_antisymm (fun x hx => mem_separableClosure_iff.2 (hsep x hx))
    (separableClosure_le _ _ E)

/-- **Theorem 4.5.3(c), the residue field of `K^T` is `κ_v^sep`** ([EP, Theorem 5.2.7]). -/
theorem residueIntermediateField_inertiaField :
    residueIntermediateField K W (inertiaField K W) =
      separableClosure (residueImage K W) (ResidueField W) := by
  rw [← residueIntermediateField_ramificationField hV hW p]
  exact IntermediateField.ext fun x => by
    rw [mem_residueIntermediateField, mem_residueIntermediateField,
      residueImage_inertiaField hV hW p]

/-- **Theorem 4.5.3(c), `f(K^T / K) = [K^T : K]`.** -/
theorem inertiaDegree_inertiaField :
    inertiaDegree K (W.comap (algebraMap (inertiaField K W) L)) =
      Module.finrank K (inertiaField K W) := by
  rw [← finrank_residueIntermediateField, residueIntermediateField_inertiaField hV hW p,
    ← residueIntermediateField_ramificationField hV hW p, finrank_residueIntermediateField,
    (relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p).2.2.2, finrank_inertiaField]

/-- **Theorem 4.5.3(c), `[K^T : K] = [κ_v^sep : κ_v]`** ([EP, Theorem 5.2.7]). -/
theorem finrank_inertiaField_eq_finrank_separableClosure :
    Module.finrank K (inertiaField K W) =
      Module.finrank (residueImage K W) (separableClosure (residueImage K W) (ResidueField W)) := by
  rw [← inertiaDegree_inertiaField hV hW p, ← residueIntermediateField_inertiaField hV hW p,
    finrank_residueIntermediateField]

/-- **Theorem 4.5.3(c), `d(K^T / K) = 1`.** -/
theorem isDefectlessExtension_inertiaField :
    IsDefectlessExtension K (W.comap (algebraMap (inertiaField K W) L)) := by
  rw [IsDefectlessExtension, defect, ramificationIndex_inertiaField hV hW p,
    inertiaDegree_inertiaField hV hW p, Nat.cast_one, one_mul]
  exact div_self (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

/-- **Theorem 4.5.3(d), `[K^V : K^T] = (Γ_{K^V} : Γ_v)`** ([EP, Theorem 5.3.3]). -/
theorem relfinrank_inertiaField_ramificationField :
    IntermediateField.relfinrank (inertiaField K W) (ramificationField K W) =
      (valueGroupImage K W).relIndex (valueGroupImage (ramificationField K W) W) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le (inertiaField_le_ramificationField K W),
    (finrank_ramificationField_inertiaField_and hV hW p).1,
    (relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p).2.2.1]

/-- **Theorem 4.5.3(d), `f(K^V / K^T) = 1`.** -/
theorem inertiaDegree_ramificationField_inertiaField :
    inertiaDegree (inertiaField K W) (W.comap (algebraMap
      (IntermediateField.extendScalars (inertiaField_le_ramificationField K W)) L)) = 1 :=
  (finrank_ramificationField_inertiaField_and hV hW p).2.2

/-- **Theorem 4.5.3(d), `d(K^V / K^T) = 1`.** -/
theorem isDefectlessExtension_ramificationField_inertiaField :
    IsDefectlessExtension (inertiaField K W) (W.comap (algebraMap
      (IntermediateField.extendScalars (inertiaField_le_ramificationField K W)) L)) := by
  obtain ⟨h1, h2, h3⟩ := finrank_ramificationField_inertiaField_and hV hW p
  rw [IsDefectlessExtension, defect, h1, h2, h3, Nat.cast_one, mul_one]
  refine div_self (Nat.cast_ne_zero.2 ?_)
  rw [← h2]
  exact (ramificationIndex_pos _ _).ne'

/-- **Theorem 4.5.3(d), `Γ_{K^V} / Γ_v` is the prime to `p` part of `Γ_w / Γ_v`** ([EP, Theorem 5.3.3]). Over a henselian field and for `L / K` finite Galois, an element `γ` of `Γ_w` lies in `Γ_{K^V}` if and only if `γ ^ n ∈ Γ_v` for some `n` prime to `p`. -/
theorem mem_valueGroupImage_ramificationField_iff (γ : W.ValueGroupˣ) :
    γ ∈ valueGroupImage (ramificationField K W) W ↔
      ∃ n : ℕ, n.Coprime p ∧ γ ^ n ∈ valueGroupImage K W := by
  constructor
  · intro hγ
    refine ⟨(valueGroupImage K W).relIndex (valueGroupImage (ramificationField K W) W), ?_,
      Subgroup.pow_relIndex_mem _ hγ⟩
    rw [(relIndex_valueGroupImage_inertiaField_eq_one_and hV hW p).2.2.1]
    exact coprime_relIndex_ramificationGroup p
  · rintro ⟨n, hn, hγn⟩
    obtain ⟨k, hk⟩ := isPGroup_valueGroup_quotient_ramificationField (K := K) (W := W) p
      (QuotientGroup.mk γ)
    have h1 : (QuotientGroup.mk γ : W.ValueGroupˣ ⧸ valueGroupImage (ramificationField K W) W) ^ n =
        1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact valueGroupImage_le_valueGroupImage W _ hγn
    have h2 := pow_gcd_eq_one.2 ⟨h1, hk⟩
    rwa [Nat.Coprime.gcd_eq_one (hn.pow_right k), pow_one, QuotientGroup.eq_one_iff] at h2

end Henselian

end Singularity.Monomialization
