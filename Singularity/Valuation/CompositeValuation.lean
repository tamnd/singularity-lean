/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Singularity.Valuation.Extension.CoarseningValueGroup

/-!
# Composite valuations

Let `O ⊆ W` be valuation rings of a field `L`, and let `k_W` be the residue field of `W`. This file proves the basic facts on composite valuations. They are part 2 of Volume 3, Lemma 2.3.2 of the handbook, for each pair `O ⊆ W` and not only for a coarsening, and they are the tools for the reduction of Volume 3, Theorem 3.1.2 of the handbook through a common overring `W`.

1. The image `Ō` of `O` in `k_W` is a valuation ring of `k_W`. An element `x ∈ W` has its residue in `Ō` if and only if `x ∈ O`, because the maximal ideal of `W` lies in `O`.
2. The map `O ↦ Ō` is an order isomorphism from the valuation rings of `L` inside `W` to the valuation rings of `k_W`. The inverse sends a valuation ring `R` of `k_W` to the set of the `x ∈ W` with residue in `R`.
3. The residue field of `O` is isomorphic to the residue field of `Ō`. The map `O → Ō` is surjective and sends the maximal ideal of `O` onto the maximal ideal of `Ō`.
4. The value group of `Ō` is isomorphic to the kernel of the map `Γ_O → Γ_W`, `v_O(x) ↦ v_W(x)`. For the coarsening `W` of `O` along a convex subgroup `Δ`, this kernel is `Δ` (`Singularity.ker_unitsMap_mapOfLE_coarsening`), so the value group of `Ō` is `Δ`.

Mathlib writes valuations multiplicatively, and the value group is the group of units `O.ValueGroupˣ`.

## Main results

* `Singularity.ValuationSubring.reductionOfLE`: the valuation ring `Ō` of `k_W`.
* `Singularity.ValuationSubring.residue_mem_reductionOfLE_iff`: for `x ∈ W`, the residue of `x` is in `Ō` if and only if `x ∈ O`.
* `Singularity.ValuationSubring.liftResidue`: the valuation ring of `L` inside `W` that belongs to a valuation ring of `k_W`.
* `Singularity.ValuationSubring.orderIsoReductionOfLE`: the order isomorphism between the valuation rings of `L` inside `W` and the valuation rings of `k_W`.
* `Singularity.ValuationSubring.residue_mem_nonunits_reductionOfLE_iff`: the maximal ideal of `Ō` is the image of the maximal ideal of `O`.
* `Singularity.ValuationSubring.residueFieldEquivReductionOfLE`: the residue fields of `O` and `Ō` are isomorphic.
* `Singularity.ValuationSubring.valueGroupReductionOfLEEquiv`: the value group of `Ō` is isomorphic to the kernel of `Γ_O → Γ_W`.
* `Singularity.nonempty_mulEquiv_valueGroup_reductionOfLE_coarsening`: for the coarsening along `Δ`, the value group of `Ō` is isomorphic to `Δ` (Lemma 2.3.2, part 2).

## What is not proved

The fundamental inequality (Volume 3, Theorem 3.1.2 of the handbook) is still not proved when two of the extension rings lie in a common valuation ring `W ≠ L`. This file gives the residue field and the value group of `Ō`, but it does not prove the rest of the reduction. The following steps are missing. For an extension `L/K`, the ring `W ∩ K` and the residue field of `W ∩ K` are not compared with the rings `Ō` of the extensions. The multiplicativity `e(O) = e(W) e(Ō)` of the ramification index is not proved. The residue fields give `f(O) = f(Ō)` only after the residue field of `O ∩ K` is identified with the residue field of `Ō ∩ k_{W ∩ K}`, and this is not proved. The induction that groups the extension rings by their common overrings and applies the inequality to the residue fields of these overrings is not in Lean.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI, Section 10.
* [EP05] A. J. Engler, A. Prestel, Valued Fields, Section 2.3.
-/

open IsLocalRing

namespace Singularity

variable {L : Type*} [Field L]

section Reduction

variable {O W : ValuationSubring L}

/-- Let `O ⊆ W` be valuation rings. An element of the maximal ideal of `W` is in the maximal ideal of `O`. -/
theorem ValuationSubring.coe_mem_nonunits_of_mem_maximalIdeal (h : O ≤ W) {x : W}
    (hx : x ∈ maximalIdeal W) : (x : L) ∈ O.nonunits :=
  ValuationSubring.nonunits_le_nonunits.mpr h (ValuationSubring.coe_mem_nonunits_iff.mpr hx)

/-- Let `O ⊆ W` be valuation rings. The maximal ideal of `W` lies in `O`. -/
theorem ValuationSubring.coe_mem_of_mem_maximalIdeal (h : O ≤ W) {x : W}
    (hx : x ∈ maximalIdeal W) : (x : L) ∈ O :=
  (O.valuation_le_one_iff _).mp
    ((O.mem_nonunits_iff.mp (ValuationSubring.coe_mem_nonunits_of_mem_maximalIdeal h hx)).le)

/-- The image of `O ∩ W` in the residue field of `W`, as a subring. -/
def ValuationSubring.reductionSubring (W O : ValuationSubring L) : Subring (ResidueField W) :=
  (O.toSubring.comap W.subtype).map (residue W)

theorem ValuationSubring.mem_reductionSubring {z : ResidueField W} :
    z ∈ ValuationSubring.reductionSubring W O ↔ ∃ x : W, (x : L) ∈ O ∧ residue W x = z :=
  Iff.rfl

/-- **The valuation ring `Ō`** (Volume 3, Lemma 2.3.2, part 2 of the handbook, for each pair `O ⊆ W`). Let `O ⊆ W` be valuation rings of `L`. The image `Ō` of `O` in the residue field `k_W` of `W` is a valuation ring of `k_W`. Let `z = res(x)` with `x ∈ W`. If `x ∉ O`, then `x` is a unit of `W`, since the maximal ideal of `W` lies in `O`. So `z⁻¹ = res(x⁻¹)` with `x⁻¹ ∈ O`. -/
noncomputable def ValuationSubring.reductionOfLE (h : O ≤ W) : ValuationSubring (ResidueField W) :=
  ValuationSubring.ofSubring (ValuationSubring.reductionSubring W O) fun z => by
    obtain ⟨x, rfl⟩ := residue_surjective (R := W) z
    by_cases hx : (x : L) ∈ O
    · exact Or.inl (ValuationSubring.mem_reductionSubring.mpr ⟨x, hx, rfl⟩)
    · right
      have hu : IsUnit x := by
        by_contra hnu
        exact hx (ValuationSubring.coe_mem_of_mem_maximalIdeal h
          ((mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hnu)))
      obtain ⟨y, hxy⟩ := hu.exists_right_inv
      have hxyL : (x : L) * (y : L) = 1 := congrArg Subtype.val hxy
      have hyL : (y : L) = (x : L)⁻¹ := eq_inv_of_mul_eq_one_right hxyL
      have hres : residue W y = (residue W x)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, hxy, map_one])
      refine ValuationSubring.mem_reductionSubring.mpr ⟨y, ?_, hres⟩
      rw [hyL]
      exact (O.mem_or_inv_mem (x : L)).resolve_left hx

theorem ValuationSubring.mem_reductionOfLE (h : O ≤ W) {z : ResidueField W} :
    z ∈ ValuationSubring.reductionOfLE h ↔ ∃ x : W, (x : L) ∈ O ∧ residue W x = z :=
  ValuationSubring.mem_reductionSubring

/-- **The elements of `Ō`** (Volume 3, Lemma 2.3.2, part 2 of the handbook). Let `O ⊆ W` and `x ∈ W`. Then the residue of `x` in `k_W` is in `Ō` if and only if `x ∈ O`. If `res(x) = res(y)` with `y ∈ O`, then `x - y` is in the maximal ideal of `W`, so it is in `O`. -/
theorem ValuationSubring.residue_mem_reductionOfLE_iff (h : O ≤ W) (x : W) :
    residue W x ∈ ValuationSubring.reductionOfLE h ↔ (x : L) ∈ O := by
  rw [ValuationSubring.mem_reductionOfLE]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hm : x - y ∈ maximalIdeal W := by
      rw [← residue_eq_zero_iff, map_sub, hyx, sub_self]
    have hxy : ((x - y : W) : L) ∈ O := ValuationSubring.coe_mem_of_mem_maximalIdeal h hm
    have he : (x : L) = ((x - y : W) : L) + (y : L) := by
      rw [show ((x - y : W) : L) = (x : L) - (y : L) from rfl, sub_add_cancel]
    rw [he]
    exact O.add_mem _ _ hxy hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The set of the `x ∈ W` whose residue is in a subring `R` of the residue field of `W`. -/
def ValuationSubring.liftResidueSubring (W : ValuationSubring L)
    (R : ValuationSubring (ResidueField W)) : Subring L :=
  (R.toSubring.comap (residue W)).map W.subtype

theorem ValuationSubring.mem_liftResidueSubring {R : ValuationSubring (ResidueField W)} {y : L} :
    y ∈ ValuationSubring.liftResidueSubring W R ↔ ∃ x : W, residue W x ∈ R ∧ (x : L) = y :=
  Iff.rfl

/-- **The valuation ring of `L` that belongs to a valuation ring of `k_W`** (Volume 3, composite valuations). Let `R` be a valuation ring of the residue field `k_W` of `W`. The set of the `x ∈ W` with residue in `R` is a valuation ring of `L`. Let `y ∈ L`. If `y ∉ W`, then `y⁻¹` is in the maximal ideal of `W`, and its residue `0` is in `R`. If `y ∈ W`, then the residue of `y` or its inverse is in `R`. -/
noncomputable def ValuationSubring.liftResidue (W : ValuationSubring L)
    (R : ValuationSubring (ResidueField W)) : ValuationSubring L :=
  ValuationSubring.ofSubring (ValuationSubring.liftResidueSubring W R) fun y => by
    by_cases hyW : y ∈ W
    · by_cases hres : residue W (⟨y, hyW⟩ : W) ∈ R
      · exact Or.inl (ValuationSubring.mem_liftResidueSubring.mpr ⟨⟨y, hyW⟩, hres, rfl⟩)
      · right
        have hinv : (residue W (⟨y, hyW⟩ : W))⁻¹ ∈ R := (R.mem_or_inv_mem _).resolve_left hres
        have h0 : residue W (⟨y, hyW⟩ : W) ≠ 0 := by
          intro h0
          rw [h0] at hres
          exact hres R.zero_mem
        obtain ⟨z, hz⟩ := ((residue_ne_zero_iff_isUnit _).mp h0).exists_right_inv
        have hzL' : y * (z : L) = 1 := congrArg Subtype.val hz
        have hzL : (z : L) = y⁻¹ := eq_inv_of_mul_eq_one_right hzL'
        have hres' : residue W z = (residue W (⟨y, hyW⟩ : W))⁻¹ :=
          eq_inv_of_mul_eq_one_right (by rw [← map_mul, hz, map_one])
        refine ValuationSubring.mem_liftResidueSubring.mpr ⟨z, ?_, hzL⟩
        rw [hres']
        exact hinv
    · right
      have hiW : y⁻¹ ∈ W := (W.mem_or_inv_mem y).resolve_left hyW
      have hn : y⁻¹ ∈ W.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff_or, inv_inv]
        exact Or.inr hyW
      have hm : (⟨y⁻¹, hiW⟩ : W) ∈ maximalIdeal W :=
        (ValuationSubring.coe_mem_nonunits_iff (a := (⟨y⁻¹, hiW⟩ : W))).mp hn
      refine ValuationSubring.mem_liftResidueSubring.mpr ⟨⟨y⁻¹, hiW⟩, ?_, rfl⟩
      rw [(residue_eq_zero_iff _).mpr hm]
      exact R.zero_mem

theorem ValuationSubring.mem_liftResidue {R : ValuationSubring (ResidueField W)} {y : L} :
    y ∈ ValuationSubring.liftResidue W R ↔ ∃ x : W, residue W x ∈ R ∧ (x : L) = y :=
  ValuationSubring.mem_liftResidueSubring

/-- An element `x ∈ W` is in `ValuationSubring.liftResidue W R` if and only if its residue is in `R`. -/
theorem ValuationSubring.coe_mem_liftResidue_iff {R : ValuationSubring (ResidueField W)}
    (x : W) : (x : L) ∈ ValuationSubring.liftResidue W R ↔ residue W x ∈ R := by
  rw [ValuationSubring.mem_liftResidue]
  constructor
  · rintro ⟨x', hx', hxx'⟩
    have he : x' = x := Subtype.ext hxx'
    rw [← he]
    exact hx'
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The valuation ring `ValuationSubring.liftResidue W R` lies in `W`. -/
theorem ValuationSubring.liftResidue_le (R : ValuationSubring (ResidueField W)) :
    ValuationSubring.liftResidue W R ≤ W := by
  intro y hy
  obtain ⟨x, -, hxy⟩ := ValuationSubring.mem_liftResidue.mp hy
  rw [← hxy]
  exact x.2

/-- The image in `k_W` of `ValuationSubring.liftResidue W R` is `R`. -/
theorem ValuationSubring.reductionOfLE_liftResidue (R : ValuationSubring (ResidueField W)) :
    ValuationSubring.reductionOfLE (ValuationSubring.liftResidue_le R) = R := by
  refine ValuationSubring.ext _ _ fun z => ?_
  obtain ⟨x, rfl⟩ := residue_surjective (R := W) z
  rw [ValuationSubring.residue_mem_reductionOfLE_iff, ValuationSubring.coe_mem_liftResidue_iff]

/-- A valuation ring `O ⊆ W` is the valuation ring that belongs to its image `Ō` in `k_W`. -/
theorem ValuationSubring.liftResidue_reductionOfLE (h : O ≤ W) :
    ValuationSubring.liftResidue W (ValuationSubring.reductionOfLE h) = O := by
  refine ValuationSubring.ext _ _ fun y => ?_
  by_cases hyW : y ∈ W
  · exact (ValuationSubring.coe_mem_liftResidue_iff (⟨y, hyW⟩ : W)).trans
      (ValuationSubring.residue_mem_reductionOfLE_iff h ⟨y, hyW⟩)
  · exact iff_of_false (fun hy => hyW (ValuationSubring.liftResidue_le _ hy))
      (fun hy => hyW (h hy))

/-- The map `O ↦ Ō` preserves and reflects the order. -/
theorem ValuationSubring.reductionOfLE_le_reductionOfLE_iff {O₁ O₂ : ValuationSubring L}
    (h₁ : O₁ ≤ W) (h₂ : O₂ ≤ W) :
    ValuationSubring.reductionOfLE h₁ ≤ ValuationSubring.reductionOfLE h₂ ↔ O₁ ≤ O₂ := by
  constructor
  · intro hle y hy
    have hx := (ValuationSubring.residue_mem_reductionOfLE_iff h₁ ⟨y, h₁ hy⟩).mpr hy
    exact (ValuationSubring.residue_mem_reductionOfLE_iff h₂ ⟨y, h₁ hy⟩).mp (hle hx)
  · intro hle z hz
    obtain ⟨x, rfl⟩ := residue_surjective (R := W) z
    exact (ValuationSubring.residue_mem_reductionOfLE_iff h₂ x).mpr
      (hle ((ValuationSubring.residue_mem_reductionOfLE_iff h₁ x).mp hz))

/-- **Valuation rings inside `W` and valuation rings of `k_W`** (Volume 3, composite valuations). Let `W` be a valuation ring of `L` with residue field `k_W`. The map `O ↦ Ō` is an order isomorphism from the valuation rings `O ⊆ W` of `L` to the valuation rings of `k_W`. -/
noncomputable def ValuationSubring.orderIsoReductionOfLE (W : ValuationSubring L) :
    {O : ValuationSubring L // O ≤ W} ≃o ValuationSubring (ResidueField W) where
  toFun O := ValuationSubring.reductionOfLE O.2
  invFun R := ⟨ValuationSubring.liftResidue W R, ValuationSubring.liftResidue_le R⟩
  left_inv O := Subtype.ext (ValuationSubring.liftResidue_reductionOfLE O.2)
  right_inv R := ValuationSubring.reductionOfLE_liftResidue R
  map_rel_iff' := fun {O₁ O₂} => ValuationSubring.reductionOfLE_le_reductionOfLE_iff O₁.2 O₂.2

/-- **The maximal ideal of `Ō`** (Volume 3, Lemma 2.3.2, part 2 of the handbook). Let `O ⊆ W` and `x ∈ W`. Then the residue of `x` is in the maximal ideal of `Ō` if and only if `x` is in the maximal ideal of `O`. -/
theorem ValuationSubring.residue_mem_nonunits_reductionOfLE_iff (h : O ≤ W) (x : W) :
    residue W x ∈ (ValuationSubring.reductionOfLE h).nonunits ↔ (x : L) ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
  by_cases h0 : residue W x = 0
  · have hn := ValuationSubring.coe_mem_nonunits_of_mem_maximalIdeal h
      ((residue_eq_zero_iff x).mp h0)
    rw [ValuationSubring.mem_nonunits_iff_or] at hn
    exact iff_of_true (Or.inl h0) hn
  · obtain ⟨y, hxy⟩ := ((residue_ne_zero_iff_isUnit x).mp h0).exists_right_inv
    have hxyL : (x : L) * (y : L) = 1 := congrArg Subtype.val hxy
    have hx0 : (x : L) ≠ 0 := left_ne_zero_of_mul_eq_one hxyL
    have hres : residue W x * residue W y = 1 := by rw [← map_mul, hxy, map_one]
    rw [← eq_inv_of_mul_eq_one_right hxyL, ← eq_inv_of_mul_eq_one_right hres,
      ValuationSubring.residue_mem_reductionOfLE_iff h y]
    simp only [h0, hx0, false_or]

/-- The map `O → Ō`, `x ↦ res(x)`. -/
noncomputable def ValuationSubring.toReductionOfLE (h : O ≤ W) :
    O →+* ValuationSubring.reductionOfLE h :=
  ((residue W).comp (ValuationSubring.inclusion O W h)).codRestrict
    (ValuationSubring.reductionOfLE h) fun x =>
      (ValuationSubring.residue_mem_reductionOfLE_iff h (ValuationSubring.inclusion O W h x)).mpr
        x.2

theorem ValuationSubring.coe_toReductionOfLE_apply (h : O ≤ W) (x : O) :
    (ValuationSubring.toReductionOfLE h x : ResidueField W) =
      residue W (ValuationSubring.inclusion O W h x) :=
  rfl

/-- The map `O → Ō` is surjective. -/
theorem ValuationSubring.surjective_toReductionOfLE (h : O ≤ W) :
    Function.Surjective (ValuationSubring.toReductionOfLE h) := by
  rintro ⟨z, hz⟩
  obtain ⟨x, hx, rfl⟩ := (ValuationSubring.mem_reductionOfLE h).mp hz
  exact ⟨⟨(x : L), hx⟩, Subtype.ext rfl⟩

/-- The map from `O` to the residue field of `Ō` is a local homomorphism: an element of `O` whose image is not zero is a unit of `O`. -/
theorem ValuationSubring.isLocalHom_residue_comp_toReductionOfLE (h : O ≤ W) :
    IsLocalHom ((residue (ValuationSubring.reductionOfLE h)).comp
      (ValuationSubring.toReductionOfLE h)) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal O := (mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hna)
  have hn : ((ValuationSubring.inclusion O W h a : W) : L) ∈ O.nonunits :=
    ValuationSubring.coe_mem_nonunits_iff.mpr hm
  have hn' := (ValuationSubring.residue_mem_nonunits_reductionOfLE_iff h _).mpr hn
  have hm' : ValuationSubring.toReductionOfLE h a ∈
      maximalIdeal (ValuationSubring.reductionOfLE h) :=
    ValuationSubring.coe_mem_nonunits_iff.mp hn'
  rw [RingHom.comp_apply, (residue_eq_zero_iff _).mpr hm'] at ha
  exact not_isUnit_zero ha

/-- **The residue field of `Ō`** (Volume 3, Lemma 2.3.2, part 2 of the handbook, for each pair `O ⊆ W`). Let `O ⊆ W` be valuation rings of `L`. The residue field of `O` is isomorphic to the residue field of the valuation ring `Ō` of `k_W`. -/
noncomputable def ValuationSubring.residueFieldEquivReductionOfLE (h : O ≤ W) :
    ResidueField O ≃+* ResidueField (ValuationSubring.reductionOfLE h) :=
  haveI := ValuationSubring.isLocalHom_residue_comp_toReductionOfLE h
  RingEquiv.ofBijective
    (ResidueField.lift ((residue (ValuationSubring.reductionOfLE h)).comp
      (ValuationSubring.toReductionOfLE h)))
    ⟨RingHom.injective _, fun z => by
      obtain ⟨w, rfl⟩ := residue_surjective (R := ValuationSubring.reductionOfLE h) z
      obtain ⟨a, rfl⟩ := ValuationSubring.surjective_toReductionOfLE h w
      exact ⟨residue O a, rfl⟩⟩

theorem ValuationSubring.residueFieldEquivReductionOfLE_residue (h : O ≤ W) (a : O) :
    ValuationSubring.residueFieldEquivReductionOfLE h (residue O a) =
      residue (ValuationSubring.reductionOfLE h) (ValuationSubring.toReductionOfLE h a) :=
  rfl

end Reduction

section ValueGroup

/-- A nonzero element `z` has value `1` if and only if `z` and `z⁻¹` are in the valuation ring. -/
theorem ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem {F : Type*} [Field F]
    (A : ValuationSubring F) {z : F} (hz : z ≠ 0) :
    A.valuation z = 1 ↔ z ∈ A ∧ z⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff z, ← A.valuation_le_one_iff z⁻¹, map_inv₀,
    inv_le_one₀ (A.valuation.pos_iff.mpr hz)]
  exact ⟨fun h1 => ⟨h1.le, h1.ge⟩, fun h2 => le_antisymm h2.1 h2.2⟩

variable {O W : ValuationSubring L}

theorem ValuationSubring.coe_unit_ne_zero (u : Wˣ) : ((u : W) : L) ≠ 0 :=
  fun h0 => u.ne_zero (Subtype.ext h0)

theorem ValuationSubring.coe_unit_inv_eq (u : Wˣ) :
    ((u : W) : L)⁻¹ = (((u⁻¹ : Wˣ) : W) : L) := by
  have h1 : ((u : W) : L) * (((u⁻¹ : Wˣ) : W) : L) = 1 := congrArg Subtype.val u.mul_inv
  exact (eq_inv_of_mul_eq_one_right h1).symm

theorem ValuationSubring.residue_unit_inv_eq (u : Wˣ) :
    (residue W (u : W))⁻¹ = residue W ((u⁻¹ : Wˣ) : W) :=
  (eq_inv_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])).symm

/-- The map from the units of `W` to the value group of `Ō`, `u ↦ v_Ō(res(u))`. -/
noncomputable def ValuationSubring.unitsToValueGroupReductionOfLE (h : O ≤ W) :
    Wˣ →* (ValuationSubring.reductionOfLE h).ValueGroupˣ where
  toFun u := Units.mk0 ((ValuationSubring.reductionOfLE h).valuation (residue W (u : W)))
    ((Valuation.ne_zero_iff _).mpr ((residue_ne_zero_iff_isUnit _).mpr u.isUnit))
  map_one' := Units.ext (by simp only [Units.val_mk0, Units.val_one, map_one])
  map_mul' u v := Units.ext (by simp only [Units.val_mk0, Units.val_mul, map_mul])

theorem ValuationSubring.coe_unitsToValueGroupReductionOfLE_apply (h : O ≤ W) (u : Wˣ) :
    (ValuationSubring.unitsToValueGroupReductionOfLE h u :
        (ValuationSubring.reductionOfLE h).ValueGroup) =
      (ValuationSubring.reductionOfLE h).valuation (residue W (u : W)) :=
  rfl

/-- The map from the units of `W` to the value group of `O`, `u ↦ v_O(u)`. -/
noncomputable def ValuationSubring.unitsToValueGroupOfLE (O W : ValuationSubring L) :
    Wˣ →* O.ValueGroupˣ where
  toFun u := Units.mk0 (O.valuation ((u : W) : L))
    ((Valuation.ne_zero_iff _).mpr (ValuationSubring.coe_unit_ne_zero u))
  map_one' := Units.ext (by
    show O.valuation (1 : L) = 1
    exact map_one _)
  map_mul' u v := Units.ext (by
    show O.valuation (((u : W) : L) * ((v : W) : L)) =
      O.valuation ((u : W) : L) * O.valuation ((v : W) : L)
    exact map_mul _ _ _)

theorem ValuationSubring.coe_unitsToValueGroupOfLE_apply (u : Wˣ) :
    (ValuationSubring.unitsToValueGroupOfLE O W u : O.ValueGroup) = O.valuation ((u : W) : L) :=
  rfl

/-- The map from the units of `W` onto the value group of `Ō` is surjective. -/
theorem ValuationSubring.surjective_unitsToValueGroupReductionOfLE (h : O ≤ W) :
    Function.Surjective (ValuationSubring.unitsToValueGroupReductionOfLE h) := by
  intro γ
  obtain ⟨z, hz⟩ := (ValuationSubring.reductionOfLE h).valuation_surjective
    (γ : (ValuationSubring.reductionOfLE h).ValueGroup)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact γ.ne_zero hz.symm
  obtain ⟨x, rfl⟩ := residue_surjective (R := W) z
  have hu : IsUnit x := (residue_ne_zero_iff_isUnit x).mp hz0
  refine ⟨hu.unit, Units.ext ?_⟩
  rw [ValuationSubring.coe_unitsToValueGroupReductionOfLE_apply, IsUnit.unit_spec]
  exact hz

/-- A unit `u` of `W` has `v_Ō(res(u)) = 1` if and only if `v_O(u) = 1`. So the two maps from the units of `W` have the same kernel. -/
theorem ValuationSubring.ker_unitsToValueGroupReductionOfLE (h : O ≤ W) :
    (ValuationSubring.unitsToValueGroupReductionOfLE h).ker =
      (ValuationSubring.unitsToValueGroupOfLE O W).ker := by
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Units.val_eq_one, ← Units.val_eq_one,
    ValuationSubring.coe_unitsToValueGroupReductionOfLE_apply,
    ValuationSubring.coe_unitsToValueGroupOfLE_apply,
    ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _
      ((residue_ne_zero_iff_isUnit _).mpr u.isUnit),
    ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ (ValuationSubring.coe_unit_ne_zero u),
    ValuationSubring.residue_unit_inv_eq, ValuationSubring.coe_unit_inv_eq,
    ValuationSubring.residue_mem_reductionOfLE_iff h, ValuationSubring.residue_mem_reductionOfLE_iff h]

/-- The image of the units of `W` in the value group of `O` is the kernel of the map `Γ_O → Γ_W`. -/
theorem ValuationSubring.range_unitsToValueGroupOfLE (h : O ≤ W) :
    (ValuationSubring.unitsToValueGroupOfLE O W).range =
      (Units.map (O.mapOfLE W h).toMonoidHom).ker := by
  ext γ
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    apply Units.ext
    rw [Units.coe_map, Units.val_one, ValuationSubring.coe_unitsToValueGroupOfLE_apply]
    exact (O.mapOfLE_valuation_apply W h _).trans (W.valuation_unit u)
  · intro hγ
    obtain ⟨x, hx⟩ := O.valuation_surjective (γ : O.ValueGroup)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact γ.ne_zero hx.symm
    have h1 : W.valuation x = 1 := by
      have h2 := congrArg Units.val hγ
      rw [Units.coe_map, Units.val_one, ← hx] at h2
      exact (O.mapOfLE_valuation_apply W h x).symm.trans h2
    obtain ⟨hxW, hxiW⟩ := (ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem W hx0).mp h1
    refine ⟨⟨⟨x, hxW⟩, ⟨x⁻¹, hxiW⟩, Subtype.ext (mul_inv_cancel₀ hx0),
      Subtype.ext (inv_mul_cancel₀ hx0)⟩, Units.ext ?_⟩
    rw [ValuationSubring.coe_unitsToValueGroupOfLE_apply]
    exact hx

/-- **The value group of `Ō`** (Volume 3, Lemma 2.3.2, part 2 of the handbook, for each pair `O ⊆ W`). Let `O ⊆ W` be valuation rings of `L`. The value group of the valuation ring `Ō` of `k_W` is isomorphic to the kernel of the map `Γ_O → Γ_W`, `v_O(x) ↦ v_W(x)`. Both groups are quotients of the units of `W` by the units of `O`. -/
noncomputable def ValuationSubring.valueGroupReductionOfLEEquiv (h : O ≤ W) :
    (ValuationSubring.reductionOfLE h).ValueGroupˣ ≃*
      (Units.map (O.mapOfLE W h).toMonoidHom).ker :=
  (QuotientGroup.quotientKerEquivOfSurjective _
      (ValuationSubring.surjective_unitsToValueGroupReductionOfLE h)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (ValuationSubring.ker_unitsToValueGroupReductionOfLE h)).trans
      ((QuotientGroup.quotientKerEquivRange _).trans
        (MulEquiv.subgroupCongr (ValuationSubring.range_unitsToValueGroupOfLE h))))

end ValueGroup

/-- **The value group of `O_v / 𝔭`** (Volume 3, Lemma 2.3.2, part 2 of the handbook). Let `Δ` be a convex subgroup of the value group of `V`, and let `W` be the coarsening of `V` along `Δ`. Then the value group of the valuation ring `O_v / 𝔭` of the residue field `W / 𝔭` is isomorphic to `Δ`. Its residue field is the residue field of `V` (`ValuationSubring.residueFieldEquivReductionOfLE`). -/
theorem nonempty_mulEquiv_valueGroup_reductionOfLE_coarsening (V : ValuationSubring L)
    {H : Subgroup V.ValueGroupˣ} (hH : IsConvexSubgroup H) :
    Nonempty ((ValuationSubring.reductionOfLE (le_coarsening V H)).ValueGroupˣ ≃* H) :=
  ⟨(ValuationSubring.valueGroupReductionOfLEEquiv (le_coarsening V H)).trans
    (MulEquiv.subgroupCongr (ker_unitsMap_mapOfLE_coarsening V hH))⟩

end Singularity
