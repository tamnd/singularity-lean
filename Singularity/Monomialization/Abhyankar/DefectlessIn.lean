/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.CorankZeroHensel
import Singularity.Monomialization.Abhyankar.DefectInduction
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
* `isDefectlessIn_of_corank_eq_zero`: the corank `0` case of Theorem 13.4.3. Over a perfect `k`, a finitely generated subfield of `Ω` of corank `0` is defectless, by the defect induction (`defect_induction`) for the relation `DefectlessOver` on henselizations of finitely generated subfields of corank `0`.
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

section Defectless

/-- The relation "`M` is defectless over `B`": `[M : B] = e(M/B) f(M/B)`. -/
def DefectlessOver (B M : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  B.relfinrank M = (valueGroup B).relIndex (valueGroup M) *
    (residueField B).relfinrank (residueField M)

/-- The degree, ramification index and inertia degree are multiplicative in towers, so defectless extensions compose. -/
theorem DefectlessOver.trans {B E M : IntermediateField k (HahnSeries ℝ κ)} (hBE : B ≤ E)
    (hEM : E ≤ M) (h₁ : DefectlessOver B E) (h₂ : DefectlessOver E M) : DefectlessOver B M := by
  unfold DefectlessOver at *
  rw [← IntermediateField.relfinrank_mul_relfinrank hBE hEM, h₁, h₂,
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ (valueGroup_mono hBE) (valueGroup_mono hEM),
    ← IntermediateField.relfinrank_mul_relfinrank (residueField_mono hBE) (residueField_mono hEM)]
  ring

/-- Ostrowski's theorem for `B = K^h`: `[M : B] = p^ν e(M/B) f(M/B)`. -/
theorem exists_relfinrank_eq_pow_mul_of_eq [IsAlgClosed (HahnSeries ℝ κ)]
    {B M : IntermediateField k (HahnSeries ℝ κ)}
    (hB : ∃ K : IntermediateField k (HahnSeries ℝ κ), B = henselizationIn K) (h : B ≤ M)
    (hfin : B.relfinrank M ≠ 0) :
    ∃ ν : ℕ, B.relfinrank M = ringExpChar κ ^ ν *
      ((valueGroup B).relIndex (valueGroup M) * (residueField B).relfinrank (residueField M)) := by
  obtain ⟨K, rfl⟩ := hB
  exact exists_relfinrank_eq_pow_mul K h hfin

/-- The corank `0` case of **Theorem 13.4.3**: let `k` be perfect and `F` a finitely generated subfield of `Ω` of corank `0`. Then `F` is defectless. This is the defect induction for the relation `[M : B] = e f` on henselizations `B = K^h` of finitely generated subfields `K` of corank `0`: heredity is `exists_henselizationIn_eq_of_corank_eq_zero`, towers are multiplicativity, cancellation and the prime-to-`p` case are Ostrowski's theorem, and an extension of degree `p` with defect would be immediate, which `mem_henselizationIn_of_corank_eq_zero` rules out. -/
theorem isDefectlessIn_of_corank_eq_zero [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : F.FG) (h0 : corank F = 0) :
    IsDefectlessIn F := by
  have : ExpChar (HahnSeries ℝ κ) (ringExpChar κ) :=
    expChar_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective _
  set P : IntermediateField k (HahnSeries ℝ κ) → Prop := fun B =>
    ∃ K : IntermediateField k (HahnSeries ℝ κ), K.FG ∧ corank K = 0 ∧ B = henselizationIn K
  have hO {B : IntermediateField k (HahnSeries ℝ κ)} (hB : P B) :
      ∃ K : IntermediateField k (HahnSeries ℝ κ), B = henselizationIn K :=
    hB.imp fun _ h => h.2.2
  have hP {B E : IntermediateField k (HahnSeries ℝ κ)} (hB : P B) (hBE : B ≤ E)
      (hfin : B.relfinrank E ≠ 0) : P E := by
    obtain ⟨K, hK, hK0, rfl⟩ := hB
    obtain ⟨K', -, hK', hK'0, he⟩ := exists_henselizationIn_eq_of_corank_eq_zero hK hK0 hBE hfin
    exact ⟨K', hK', hK'0, he.symm⟩
  intro L hHL hfin
  refine defect_induction (ringExpChar κ) P DefectlessOver hP ?_ ?_ ?_ ?_ ⟨F, hF, h0, rfl⟩
    hHL hfin
  · -- towers
    intro B E M _ hBE hEM _ h₁ h₂
    exact h₁.trans hBE hEM h₂
  · -- cancellation: `p^(ν + μ) e f = e f` with `e f ≠ 0` forces `ν = 0`
    intro B E M hB hBE hEM hfin h
    have hBEfin : B.relfinrank E ≠ 0 := fun h' => hfin (by
      rw [← IntermediateField.relfinrank_mul_relfinrank hBE hEM, h', zero_mul])
    have hEMfin : E.relfinrank M ≠ 0 := fun h' => hfin (by
      rw [← IntermediateField.relfinrank_mul_relfinrank hBE hEM, h', mul_zero])
    obtain ⟨ν, hν⟩ := exists_relfinrank_eq_pow_mul_of_eq (hO hB) hBE hBEfin
    obtain ⟨μ, hμ⟩ := exists_relfinrank_eq_pow_mul_of_eq (hO (hP hB hBE hBEfin)) hEM hEMfin
    have hX : (valueGroup B).relIndex (valueGroup M) *
        (residueField B).relfinrank (residueField M) ≠ 0 := h ▸ hfin
    have hmul : ringExpChar κ ^ ν * ringExpChar κ ^ μ *
        ((valueGroup B).relIndex (valueGroup M) * (residueField B).relfinrank (residueField M)) =
        1 * ((valueGroup B).relIndex (valueGroup M) *
          (residueField B).relfinrank (residueField M)) := by
      rw [one_mul, ← AddSubgroup.relIndex_mul_relIndex _ _ _ (valueGroup_mono hBE)
          (valueGroup_mono hEM), ← IntermediateField.relfinrank_mul_relfinrank
          (residueField_mono hBE) (residueField_mono hEM)]
      calc _ = ringExpChar κ ^ ν * ((valueGroup B).relIndex (valueGroup E) *
              (residueField B).relfinrank (residueField E)) *
            (ringExpChar κ ^ μ * ((valueGroup E).relIndex (valueGroup M) *
              (residueField E).relfinrank (residueField M))) := by ring
        _ = B.relfinrank M := by
          rw [← hν, ← hμ, IntermediateField.relfinrank_mul_relfinrank hBE hEM]
        _ = _ := by
          rw [h, ← AddSubgroup.relIndex_mul_relIndex _ _ _ (valueGroup_mono hBE)
            (valueGroup_mono hEM), ← IntermediateField.relfinrank_mul_relfinrank
            (residueField_mono hBE) (residueField_mono hEM)]
    have h1 : ringExpChar κ ^ ν = 1 := Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_ne_zero hX) hmul)
    unfold DefectlessOver
    rw [hν, h1, one_mul]
  · -- degree prime to `p`
    intro B E hB hBE hfin hp
    obtain ⟨ν, hν⟩ := exists_relfinrank_eq_pow_mul_of_eq (hO hB) hBE hfin
    unfold DefectlessOver
    rcases hp with hp | hp
    · rw [hν, hp, one_pow, one_mul]
    · cases ν with
      | zero => rw [hν, pow_zero, one_mul]
      | succ ν =>
        exact (hp ⟨_, by rw [hν, pow_succ', mul_assoc]⟩).elim
  · -- degree `p`: a defect would make the extension immediate
    intro B E hB hBE hn
    have hp0 : ringExpChar κ ≠ 0 :=
      (expChar_is_prime_or_one κ (ringExpChar κ)).elim Nat.Prime.ne_zero (by omega)
    obtain ⟨ν, hν⟩ := exists_relfinrank_eq_pow_mul_of_eq (hO hB) hBE (hn ▸ hp0)
    unfold DefectlessOver
    by_cases hpν : ringExpChar κ ^ ν = 1
    · rw [hν, hpν, one_mul]
    exfalso
    have hν0 : ν ≠ 0 := by rintro rfl; exact hpν (pow_zero (ringExpChar κ))
    have hp1 : ringExpChar κ ≠ 1 := by rintro hp; exact hpν (by rw [hp, one_pow])
    -- `p ≤ p^ν`, so `e f = 1`.
    have hle : ringExpChar κ ≤ ringExpChar κ ^ ν :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hp0)) (dvd_pow_self (ringExpChar κ) hν0)
    have hef : (valueGroup B).relIndex (valueGroup E) *
        (residueField B).relfinrank (residueField E) = 1 := by
      have hX : (valueGroup B).relIndex (valueGroup E) *
          (residueField B).relfinrank (residueField E) ≠ 0 := by
        intro h; rw [h, mul_zero] at hν; exact hp0 (hn ▸ hν)
      have : ringExpChar κ ^ ν * ((valueGroup B).relIndex (valueGroup E) *
          (residueField B).relfinrank (residueField E)) ≤ ringExpChar κ ^ ν * 1 := by
        rw [mul_one, ← hν, hn]; exact hle
      have := Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero (pow_ne_zero _ hp0))
      omega
    have hval : valueGroup E ≤ valueGroup B :=
      AddSubgroup.relIndex_eq_one.1 (Nat.eq_one_of_mul_eq_one_right hef)
    have hres : residueField E ≤ residueField B :=
      IntermediateField.relfinrank_eq_one_iff.1 (Nat.eq_one_of_mul_eq_one_left hef)
    -- Some `a ∈ E` is not in `B`, yet Lemma A puts it in `B`.
    obtain ⟨a, haE, haB⟩ : ∃ a ∈ E, a ∉ B := by
      by_contra! h
      exact hp1 (hn ▸ IntermediateField.relfinrank_eq_one_iff.2 h)
    obtain ⟨K, hK, hK0, rfl⟩ := hB
    set L := IntermediateField.extendScalars hBE
    have : FiniteDimensional (henselizationIn K) L := by
      refine Module.finite_of_finrank_pos (Nat.pos_of_ne_zero ?_)
      rw [← IntermediateField.relfinrank_eq_finrank_of_le hBE, hn]
      exact hp0
    have hadj : (IntermediateField.adjoin (henselizationIn K) {a}).restrictScalars k ≤ E :=
      fun x hx => (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 haE) :
        IntermediateField.adjoin (henselizationIn K) {a} ≤ L) hx
    exact haB (mem_henselizationIn_of_corank_eq_zero hK hK0
      ((isAlgebraic_algHom_iff L.val Subtype.val_injective).2
        (Algebra.IsAlgebraic.isAlgebraic (⟨a, haE⟩ : L)))
      ((valueGroup_mono hadj).trans hval) ((residueField_mono hadj).trans hres))

end Defectless

end Singularity.Monomialization
