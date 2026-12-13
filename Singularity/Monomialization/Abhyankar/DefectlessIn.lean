/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Stability
import Singularity.Monomialization.Valuation.Ostrowski
import Singularity.Monomialization.Valuation.PerfectHullExample

/-!
# Ostrowski's theorem for subfields of `Ω`

Theorem 4.4.4 of Volume 10 of the handbook, the theorem of Ostrowski, in the form used for subfields of `Ω = κ((t^ℝ))`: let `B ⊆ M` be subfields of `Ω` with `M` finite over `B`, and let the valuation ring of `B` be a henselian local ring, for example `B = K^h` a henselization. Then `[M : B] = p^ν e f`, where `p` is the characteristic exponent of `κ`, `e` is the index of the value group of `B` in that of `M`, and `f` is the degree of the residue field of `M` over that of `B`.

The abstract theorem (`Singularity.Monomialization.exists_defect_eq_pow_of_isHenselian`) is stated for a valuation ring `V` of a field `B` and its extension `W` to `M`, with `e` the index of `B^× O_w^×` in `M^×` and `f` the degree of the residue field of `W` over the image of the residue field of `V`. This file translates both numbers into the language of subfields of `Ω`.

* The residue field of the valuation ring `{x ∈ E : |x| ≤ 1}` of a field `E` over `Ω` embeds in `κ` by `x ↦` the constant coefficient of `x` (`comapResidueFieldHom`). For a subfield `M` of `Ω` its image is the residue field `κ_M`, and the image of the residue field of `B` is `κ_B`. So `f = [κ_M : κ_B]` (`inertiaDegree_extendScalars`).
* The map `M^× → ℝ`, `z ↦ ord z`, has image the value group `|M^×|` and kernel the units of the valuation ring, and the preimage of `|B^×|` is `B^× O_w^×`. So `e = (|M^×| : |B^×|)` (`ramificationIndex_extendScalars`).

## Main results

* `exists_relfinrank_eq_pow_mul_of_henselianLocalRing`: `[M : B] = p^ν e f` when the valuation ring of `B` is a henselian local ring.
* `exists_relfinrank_eq_pow_mul`: the same for `B = K^h`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Residue

variable {E : Type u} [Field E] [Algebra E (HahnSeries ℝ κ)]

/-- An element of the valuation ring `{x ∈ E : |x| ≤ 1}` of `E` has absolute value at most `1` in `Ω`. -/
theorem absVal_le_one_of_mem_comap
    (x : (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ))) :
    absVal (algebraMap E (HahnSeries ℝ κ) x) ≤ 1 :=
  (Valuation.mem_valuationSubring_iff _ _).1 (ValuationSubring.mem_comap.1 x.2)

/-- An element `x ∈ E` with `|x| ≤ 1` lies in the valuation ring of `E`. -/
theorem mem_comap_of_absVal_le_one {x : E} (hx : absVal (algebraMap E (HahnSeries ℝ κ) x) ≤ 1) :
    x ∈ (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ)) :=
  ValuationSubring.mem_comap.2 ((Valuation.mem_valuationSubring_iff _ _).2 hx)

/-- A unit `u` of `E` is a unit of the valuation ring of `E` if and only if `|u| = 1`. -/
theorem mem_unitGroup_comap_absVal_iff (u : Eˣ) :
    u ∈ ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ))).unitGroup ↔ absVal (algebraMap E (HahnSeries ℝ κ) u) = 1 :=
  (ValuationSubring.mem_unitGroup_iff _ _).trans
    ((Singularity.valuation_comap_eq_one_iff _ _ _).trans
      (Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one.symm)

variable (E) in
/-- The residue map from the valuation ring of `E` to `κ`: `x ↦` the constant coefficient of `x`. -/
noncomputable def comapResidueHom :
    (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ)) →+* κ where
  toFun x := residue (algebraMap E (HahnSeries ℝ κ) x)
  map_one' := by simpa using residue_C (1 : κ)
  map_mul' x y := by
    change residue (algebraMap E _ ((x : E) * y)) = _
    rw [map_mul]
    exact residue_mul (absVal_le_one_of_mem_comap x) (absVal_le_one_of_mem_comap y)
  map_zero' := by simpa using residue_C (0 : κ)
  map_add' x y := by
    change residue (algebraMap E _ ((x : E) + y)) = _
    rw [map_add]
    exact residue_add _ _

instance : IsLocalHom (comapResidueHom (κ := κ) E) := by
  refine ⟨fun x hx => ?_⟩
  have h1 : absVal (algebraMap E (HahnSeries ℝ κ) x) = 1 :=
    (absVal_le_one_of_mem_comap x).antisymm
      (not_lt.1 fun h => hx.ne_zero (residue_eq_zero_of_absVal_lt_one h))
  exact (ValuationSubring.valuation_eq_one_iff _ x).2
    ((Singularity.valuation_comap_eq_one_iff _ _ _).2
      ((Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one.1 h1))

variable (E) in
/-- The residue field of the valuation ring of `E` embeds in `κ`. -/
noncomputable def comapResidueFieldHom :
    IsLocalRing.ResidueField ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ))) →+* κ :=
  IsLocalRing.ResidueField.lift (comapResidueHom E)

theorem comapResidueFieldHom_residue
    (x : (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ))) :
    comapResidueFieldHom E (IsLocalRing.residue _ x) = residue (algebraMap E (HahnSeries ℝ κ) x) :=
  rfl

/-- The image of the residue field of the valuation ring of `E` in `κ`: the residues of the elements `x ∈ E` with `|x| ≤ 1`. -/
theorem mem_range_comapResidueFieldHom {c : κ} :
    c ∈ (comapResidueFieldHom E).range ↔ ∃ x : E,
      absVal (algebraMap E (HahnSeries ℝ κ) x) ≤ 1 ∧ residue (algebraMap E (HahnSeries ℝ κ) x) = c := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨x, absVal_le_one_of_mem_comap x, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨IsLocalRing.residue _ ⟨x, mem_comap_of_absVal_le_one hx⟩, rfl⟩

/-- The residue field of the valuation ring of `E` has the characteristic exponent of `κ`. -/
theorem expChar_comapResidueField :
    ExpChar (IsLocalRing.ResidueField ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ)))) (ringExpChar κ) :=
  (comapResidueFieldHom E).expChar (comapResidueFieldHom E).injective _

end Residue

section Ostrowski

variable {B M : IntermediateField k (HahnSeries ℝ κ)}

/-- The inertia degree of `M / B` for the valuation ring of `M` is the degree `[κ_M : κ_B]` of the residue fields in `κ`. -/
theorem inertiaDegree_extendScalars (h : B ≤ M) :
    inertiaDegree B ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap (IntermediateField.extendScalars h) (HahnSeries ℝ κ))) =
      (residueField B).relfinrank (residueField M) := by
  set L := IntermediateField.extendScalars h
  set W := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
    (algebraMap L (HahnSeries ℝ κ))
  set φ := comapResidueFieldHom (κ := κ) L
  have hrange (c : κ) : c ∈ φ.range ↔ c ∈ residueField M := by
    rw [mem_range_comapResidueFieldHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x.2, hx⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hf1⟩, rfl⟩
      exact ⟨⟨f, hf⟩, hf1, rfl⟩
  have hset : φ '' (IsLocalRing.residue W '' {x : W | (x : L) ∈ Set.range (algebraMap B L)}) =
      ((residueField B).toSubfield : Set κ) := by
    ext c
    constructor
    · rintro ⟨_, ⟨x, ⟨b, hb⟩, rfl⟩, rfl⟩
      have hxb : algebraMap L (HahnSeries ℝ κ) x = (b : HahnSeries ℝ κ) := by
        rw [← hb]
        rfl
      refine ⟨b, ⟨b.2, ?_⟩, ?_⟩
      · rw [← hxb]
        exact absVal_le_one_of_mem_comap x
      · rw [comapResidueFieldHom_residue, hxb]
    · rintro ⟨f, ⟨hf, hf1⟩, rfl⟩
      refine ⟨IsLocalRing.residue W ⟨algebraMap B L ⟨f, hf⟩, mem_comap_of_absVal_le_one hf1⟩,
        ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩, rfl⟩
  have himage : (residueImage B W).map φ = (residueField B).toSubfield := by
    rw [residueImage, RingHom.map_field_closure, hset, Subfield.closure_eq]
  have hi (y : residueImage B W) : φ y ∈ residueField B := by
    have : φ y ∈ (residueImage B W).map φ := ⟨y, y.2, rfl⟩
    rwa [himage] at this
  let i : residueImage B W ≃+* residueField B :=
    RingEquiv.ofBijective ((φ.comp (residueImage B W).subtype).codRestrict _ hi)
      ⟨fun a b hab => Subtype.ext (φ.injective (congrArg Subtype.val hab)), fun c => by
        have : (c : κ) ∈ (residueImage B W).map φ := by
          rw [himage]
          exact c.2
        obtain ⟨y, hy, hyc⟩ := this
        exact ⟨⟨y, hy⟩, Subtype.ext hyc⟩⟩
  let j : IsLocalRing.ResidueField W ≃+* IntermediateField.extendScalars (residueField_mono h) :=
    RingEquiv.ofBijective (φ.codRestrict _ fun y => (hrange _).1 ⟨y, rfl⟩)
      ⟨fun a b hab => φ.injective (congrArg Subtype.val hab), fun c => by
        obtain ⟨y, hy⟩ := (hrange c).2 c.2
        exact ⟨y, Subtype.ext hy⟩⟩
  rw [IntermediateField.relfinrank_eq_finrank_of_le (residueField_mono h)]
  exact Algebra.finrank_eq_of_equiv_equiv i j (RingHom.ext fun _ => rfl)

/-- The ramification index of `M / B` for the valuation ring of `M` is the index `(|M^×| : |B^×|)` of the value groups in `ℝ`. -/
theorem ramificationIndex_extendScalars (h : B ≤ M) :
    ramificationIndex B ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap (IntermediateField.extendScalars h) (HahnSeries ℝ κ))) =
      (valueGroup B).relIndex (valueGroup M) := by
  set L := IntermediateField.extendScalars h
  set W := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
    (algebraMap L (HahnSeries ℝ κ))
  have ne0 (u : Lˣ) : ((u : L) : HahnSeries ℝ κ) ≠ 0 := fun h0 =>
    u.ne_zero (ZeroMemClass.coe_eq_zero.1 h0)
  -- The order map `M^× → ℝ`, written multiplicatively.
  let ord : Lˣ →* Multiplicative ℝ :=
    { toFun := fun u => Multiplicative.ofAdd ((u : L) : HahnSeries ℝ κ).order
      map_one' := by simp
      map_mul' := fun u v => by
        change Multiplicative.ofAdd (((u : L) : HahnSeries ℝ κ) * (v : L)).order = _
        rw [HahnSeries.order_mul (ne0 u) (ne0 v), ofAdd_add] }
  have hrange : ord.range = AddSubgroup.toSubgroup (valueGroup M) := by
    ext g
    rw [Multiplicative.mem_toSubgroup]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, (u : L).2, ne0 u, rfl⟩
    · rintro ⟨f, hf, hf0, hfg⟩
      have hf0' : (⟨f, hf⟩ : L) ≠ 0 := fun h0 => hf0 (congrArg Subtype.val h0)
      exact ⟨Units.mk0 _ hf0', by
        change Multiplicative.ofAdd f.order = g
        rw [hfg, ofAdd_toAdd]⟩
  have hH : W.unitGroup ⊔ (Units.map (algebraMap B L : B →* L)).range =
      (AddSubgroup.toSubgroup (valueGroup B)).comap ord := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro u hu
      rw [Subgroup.mem_comap, Multiplicative.mem_toSubgroup]
      have h1 : absVal ((u : L) : HahnSeries ℝ κ) = 1 := (mem_unitGroup_comap_absVal_iff u).1 hu
      change ((u : L) : HahnSeries ℝ κ).order ∈ valueGroup B
      rw [order_eq_zero_of_absVal_eq_one h1]
      exact (valueGroup B).zero_mem
    · rintro _ ⟨b, rfl⟩
      rw [Subgroup.mem_comap, Multiplicative.mem_toSubgroup]
      have hb0 : ((b : B) : HahnSeries ℝ κ) ≠ 0 := fun h0 =>
        b.ne_zero (ZeroMemClass.coe_eq_zero.1 h0)
      exact ⟨_, (b : B).2, hb0, rfl⟩
    · intro u hu
      rw [Subgroup.mem_comap, Multiplicative.mem_toSubgroup] at hu
      obtain ⟨f, hf, hf0, hford⟩ := hu
      have hf0' : (⟨f, hf⟩ : B) ≠ 0 := fun h0 => hf0 (congrArg Subtype.val h0)
      set b : Bˣ := Units.mk0 _ hf0'
      set v : Lˣ := u * (Units.map (algebraMap B L : B →* L) b)⁻¹
      have hvu : ((u : L) : HahnSeries ℝ κ) = ((v : L) : HahnSeries ℝ κ) * f := by
        have : u = v * Units.map (algebraMap B L : B →* L) b := by
          rw [inv_mul_cancel_right]
        rw [this]
        rfl
      have hv : v ∈ W.unitGroup := by
        rw [mem_unitGroup_comap_absVal_iff]
        change absVal ((v : L) : HahnSeries ℝ κ) = 1
        have hord : ((u : L) : HahnSeries ℝ κ).order = f.order := hford.symm
        rw [hvu, HahnSeries.order_mul (ne0 v) hf0] at hord
        rw [absVal_of_ne_zero (ne0 v), show ((v : L) : HahnSeries ℝ κ).order = 0 by linarith]
        simp
      rw [show u = v * Units.map (algebraMap B L : B →* L) b by rw [inv_mul_cancel_right]]
      exact Subgroup.mul_mem_sup hv ⟨b, rfl⟩
  rw [ramificationIndex, hH, Subgroup.index_comap, hrange, AddSubgroup.relIndex_toSubgroup]

/-- **Theorem 4.4.4**, Ostrowski's theorem, for subfields of `Ω`. Let `Ω` be algebraically closed, `B ⊆ M` subfields of `Ω` with `M` finite over `B`, and let the valuation ring of `B` be a henselian local ring. Then `[M : B] = p^ν e f`, with `p` the characteristic exponent of `κ`, `e = (|M^×| : |B^×|)` and `f = [κ_M : κ_B]`. -/
theorem exists_relfinrank_eq_pow_mul_of_henselianLocalRing [IsAlgClosed (HahnSeries ℝ κ)]
    [HenselianLocalRing ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap B (HahnSeries ℝ κ)))]
    (h : B ≤ M) (hfin : B.relfinrank M ≠ 0) :
    ∃ ν : ℕ, B.relfinrank M = ringExpChar κ ^ ν *
      ((valueGroup B).relIndex (valueGroup M) * (residueField B).relfinrank (residueField M)) := by
  set V := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring
  set L := IntermediateField.extendScalars h
  rw [IntermediateField.relfinrank_eq_finrank_of_le h] at hfin ⊢
  have : FiniteDimensional B L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  have : ExpChar (IsLocalRing.ResidueField (V.comap (algebraMap B (HahnSeries ℝ κ))))
      (ringExpChar κ) := expChar_comapResidueField
  have hW : IsExtension (V.comap (algebraMap B (HahnSeries ℝ κ)))
      (V.comap (algebraMap L (HahnSeries ℝ κ))) := by
    rw [IsExtension, ValuationSubring.comap_comap]
    rfl
  obtain ⟨ν, hν⟩ := exists_defect_eq_pow_of_isHenselian _ (isHenselian_of_henselianLocalRing V)
    (ringExpChar κ) _ hW
  have hef := Nat.mul_pos (ramificationIndex_pos B (V.comap (algebraMap L (HahnSeries ℝ κ))))
    (inertiaDegree_pos B (V.comap (algebraMap L (HahnSeries ℝ κ))))
  rw [defect, div_eq_iff (by exact_mod_cast hef.ne'), ramificationIndex_extendScalars h,
    inertiaDegree_extendScalars h] at hν
  exact ⟨ν, by exact_mod_cast hν⟩

/-- **Theorem 4.4.4**, Ostrowski's theorem, over a henselization in `Ω`. Let `Ω` be algebraically closed, `K` a subfield of `Ω` and `M ⊇ K^h` finite over `K^h`. Then `[M : K^h] = p^ν e f`, with `p` the characteristic exponent of `κ`, `e` the index of the value groups and `f` the degree of the residue fields. -/
theorem exists_relfinrank_eq_pow_mul [IsAlgClosed (HahnSeries ℝ κ)]
    (K : IntermediateField k (HahnSeries ℝ κ)) (hM : henselizationIn K ≤ M)
    (hfin : (henselizationIn K).relfinrank M ≠ 0) :
    ∃ ν : ℕ, (henselizationIn K).relfinrank M = ringExpChar κ ^ ν *
      ((valueGroup (henselizationIn K)).relIndex (valueGroup M) *
        (residueField (henselizationIn K)).relfinrank (residueField M)) := by
  have : HenselianLocalRing ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap (henselizationIn K) (HahnSeries ℝ κ))) :=
    henselianLocalRing_henselizationOver (F := K) _
  exact exists_relfinrank_eq_pow_mul_of_henselianLocalRing hM hfin

end Ostrowski

end Singularity.Monomialization
