/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.MaximalImmediate
import Singularity.Monomialization.Valuation.Ostrowski
import Singularity.Monomialization.Valuation.PerfectHullExample
import Singularity.Valuation.Extension.HenselizationImmediate

/-!
# Algebraically maximal, henselian and defectless fields

Proposition 4.6.7 of Volume 10 of the handbook, for the notions of Definitions 4.4.2, 4.5.1 and 4.6.3 (`Singularity.Monomialization.IsDefectless`, `Singularity.Monomialization.IsHenselian` and `Singularity.Monomialization.IsAlgebraicallyMaximal`): every algebraically maximal field is henselian, and every henselian defectless field is algebraically maximal.

## Main results

* `Singularity.Monomialization.exists_isImmediate_isHenselian`: the properties of the henselization of Definition 4.5.1 that the book cites [EP, Section 5.2]. Every valued field `(K, v)` has an algebraic extension `(K^h, v^h)` that is immediate and henselian.
* `Singularity.Monomialization.IsExtension.eq_of_surjective`: if `K → L` is onto, then `v` has at most one extension to `L`.
* `Singularity.Monomialization.IsHenselian.of_surjective`: if `K → L` is onto and `w` extends `v` and is henselian, then `v` is henselian.
* `Singularity.Monomialization.IsAlgebraicallyMaximal.isHenselian`: Proposition 4.6.7(a).
* `Singularity.Monomialization.IsDefectless.isAlgebraicallyMaximal`: Proposition 4.6.7(b).
* `Singularity.Monomialization.isAlgebraicallyMaximal_of_charZero`: the remark after Proposition 4.6.7. A henselian field with residue field of characteristic `0` is algebraically maximal, from the named input `RamificationTheory` of Theorem 4.5.3.

## The proof

The proof is the book's. For the henselization, let `Ω` be an algebraic closure of `K` and `w` an extension of `v` to `Ω`. The henselization `K^h = Singularity.henselizationOver w` is the fixed field of the decomposition group in the separable closure of `K` in `Ω`. Its valuation ring is a henselian local ring (`Singularity.henselianLocalRing_henselizationOver`), so `v^h` has a unique extension to each algebraic extension (`Singularity.Monomialization.isHenselian_of_henselianLocalRing`). It has the value group and the residue field of `K` (`Singularity.exists_valuation_algebraMap_eq_of_mem_henselizationOver` and `Singularity.exists_valuation_sub_lt_one_of_mem_henselizationOver`), so it is immediate by the criterion `Singularity.Monomialization.isImmediate_iff`.

For (a), let `(K^h, v^h)` be as above. It is algebraic and immediate over `K`, so `K^h = K`, and `K` is henselian since `K^h` is. Here `K^h = K` means that `K → K^h` is onto, and the uniqueness of extensions is moved from `K^h` to `K` along this map: an algebraic extension `M` of `K` is an algebraic extension of `K^h`, and the extensions of `v` to `M` all restrict to `v^h`, since `v` has only one extension to `K^h`.

For (b), let `(L, w) / (K, v)` be algebraic and immediate, and let `a ∈ L`. Then `K(a) / K` is finite, and it is immediate, by Proposition 4.4.5 (`ramificationIndex_mul` and `inertiaDegree_mul`) for `K ⊆ K(a) ⊆ L`. Since `K` is defectless, `[K(a) : K] = d e f = 1`, so `a ∈ K`.

## Choices

`IsDefectless V` asks that every finite extension of `K` be defectless, without asking that `K` be henselian. Part (b) holds in this form: the proof does not use that `K` is henselian.
-/

open IsLocalRing

universe u

namespace Singularity.Monomialization

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}

/-- If `K → L` is onto, then `v` has at most one extension to `L`. -/
theorem IsExtension.eq_of_surjective (h : Function.Surjective (algebraMap K L))
    {W₁ W₂ : ValuationSubring L} (h₁ : IsExtension V W₁) (h₂ : IsExtension V W₂) : W₁ = W₂ := by
  unfold IsExtension at h₁ h₂
  ext x
  obtain ⟨c, rfl⟩ := h x
  change c ∈ W₁.comap (algebraMap K L) ↔ c ∈ W₂.comap (algebraMap K L)
  rw [h₁, h₂]

/-- If `K → L` is onto, `w` extends `v` and `w` is henselian, then `v` is henselian. An algebraic extension `M` of `K` is an algebraic extension of `L` through the inverse of `K → L`, and every extension of `v` to `M` restricts to `w`. -/
theorem IsHenselian.of_surjective (h : Function.Surjective (algebraMap K L)) {W : ValuationSubring L}
    (hW : IsExtension V W) (hW' : IsHenselian W) : IsHenselian V := by
  intro M _ _ hM
  let e : K ≃ₐ[K] L := AlgEquiv.ofBijective (Algebra.ofId K L) ⟨(algebraMap K L).injective, h⟩
  let _ : Algebra L M := ((algebraMap K M).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K M c = algebraMap K M (e.symm (e c))
    rw [AlgEquiv.symm_apply_apply]
  have := hM
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.extendScalars (algebraMap K L).injective
  obtain ⟨U, hU, huniq⟩ := hW' M inferInstance
  exact ⟨U, hW.trans hU, fun U' hU' => huniq U'
    (IsExtension.eq_of_surjective h (IsExtension.comap (L := L) hU') hW)⟩

variable (V) in
/-- **The henselization** (Definition 4.5.1), with the properties that the book cites [EP, Section 5.2] and that Proposition 4.6.7(a) uses: every valued field `(K, v)` has an algebraic extension `(K^h, v^h)` that is immediate and henselian. The field `K^h` is `Singularity.henselizationOver w` in an algebraic closure `Ω` of `K`, for an extension `w` of `v` to `Ω`. -/
theorem exists_isImmediate_isHenselian : ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
    (W : ValuationSubring L), Algebra.IsAlgebraic K L ∧ IsExtension V W ∧ IsImmediate K W ∧
      IsHenselian W := by
  let Ω := AlgebraicClosure K
  obtain ⟨w, hw⟩ := ValuationSubring.exists_comap_eq (L := Ω) V
  let H := henselizationOver (F := K) w
  have : HenselianLocalRing (w.comap (algebraMap H Ω)) := henselianLocalRing_henselizationOver w
  refine ⟨H, inferInstance, inferInstance, w.comap (algebraMap H Ω), inferInstance, ?_, ?_,
    isHenselian_of_henselianLocalRing w⟩
  · rw [IsExtension, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hw
  refine isImmediate_iff.2 fun y hy => ?_
  have hy0 : (y : Ω) ≠ 0 := by exact_mod_cast hy
  obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_henselizationOver w y.2
  have hc0 : w.valuation (algebraMap K Ω c) ≠ 0 := by
    rw [hc]
    exact (Valuation.ne_zero_iff _).2 hy0
  have hc0' : algebraMap K Ω c ≠ 0 := (Valuation.ne_zero_iff _).1 hc0
  have hzH : (y : Ω) / algebraMap K Ω c ∈ H := div_mem y.2 (H.algebraMap_mem c)
  have hzW : (y : Ω) / algebraMap K Ω c ∈ w := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hy0)]
  obtain ⟨d, -, hd⟩ := exists_valuation_sub_lt_one_of_mem_henselizationOver w hzH hzW
  refine ⟨c * d, ?_⟩
  rw [← not_le, valuation_comap_le_iff, not_le, map_sub, ← IsScalarTower.algebraMap_apply]
  have e : algebraMap H Ω y - algebraMap K Ω (c * d) =
      algebraMap K Ω c * ((y : Ω) / algebraMap K Ω c - algebraMap K Ω d) := by
    rw [map_mul, mul_sub, mul_div_cancel₀ _ hc0']
    rfl
  rw [e, map_mul]
  change _ < w.valuation (y : Ω)
  rw [← hc]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 hc0) hd

/-- **Proposition 4.6.7(a).** Every algebraically maximal field is henselian. The henselization `K^h` is algebraic and immediate over `K` (`exists_isImmediate_isHenselian`), so `K^h = K`, and `K^h` is henselian. -/
theorem IsAlgebraicallyMaximal.isHenselian (hV : IsAlgebraicallyMaximal V) : IsHenselian V := by
  obtain ⟨L, _, _, W, hL, hW, hWi, hWh⟩ := exists_isImmediate_isHenselian V
  exact IsHenselian.of_surjective (hV L hL W hW hWi) hW hWh

/-- **Proposition 4.6.7(b).** Every defectless field is algebraically maximal. Let `(L, w) / (K, v)` be algebraic and immediate, and `a ∈ L`. Then `K(a) / K` is finite and immediate, so `[K(a) : K] = d e f = 1`, and `a ∈ K`. The book states this for a henselian defectless field, and the proof does not use that `K` is henselian. -/
theorem IsDefectless.isAlgebraicallyMaximal (hV : IsDefectless V) : IsAlgebraicallyMaximal V := by
  intro L _ _ hL W hW hWi a
  let F := IntermediateField.adjoin K {a}
  have : FiniteDimensional K F :=
    IntermediateField.adjoin.finiteDimensional (hL.isAlgebraic a).isIntegral
  have he := ramificationIndex_mul (L := F) K W
  have hf := inertiaDegree_mul (L := F) K W
  rw [hWi.1] at he
  rw [hWi.2] at hf
  have hd := hV F inferInstance (W.comap (algebraMap F L)) hW.comap
  rw [IsDefectlessExtension, defect, (mul_eq_one.mp he.symm).2,
    (mul_eq_one.mp hf.symm).2] at hd
  have h1 : Module.finrank K F = 1 := by simpa using hd
  have ha : a ∈ F := IntermediateField.mem_adjoin_simple_self K a
  rw [IntermediateField.finrank_eq_one_iff.mp h1, IntermediateField.mem_bot] at ha
  exact ha

/-- The remark after **Proposition 4.6.7**: a henselian field whose residue field has characteristic `0` is algebraically maximal, given the named input `RamificationTheory` of Theorem 4.5.3. It is defectless by Ostrowski's lemma (`isDefectless_of_charZero`), so (b) applies. -/
theorem isAlgebraicallyMaximal_of_charZero (hR : RamificationTheory.{u}) (hV : IsHenselian V)
    [CharZero (ResidueField V)] : IsAlgebraicallyMaximal V :=
  (isDefectless_of_charZero hR V hV).isAlgebraicallyMaximal

end Singularity.Monomialization
