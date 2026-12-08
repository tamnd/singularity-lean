/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Ostrowski

/-!
# Algebraically maximal, henselian and defectless fields

Proposition 4.6.7 of Volume 10 of the handbook, for the notions of Definitions 4.4.2, 4.5.1 and 4.6.3 (`Singularity.Monomialization.IsDefectless`, `Singularity.Monomialization.IsHenselian` and `Singularity.Monomialization.IsAlgebraicallyMaximal`): every algebraically maximal field is henselian, and every henselian defectless field is algebraically maximal.

## Main definitions

* `Singularity.Monomialization.HenselizationProperties`: the named input. Every valued field `(K, v)` has an algebraic extension `(K^h, v^h)` that is immediate and henselian. These are properties of the henselization of Definition 4.5.1, which the book cites [EP, Section 5.2].

## Main results

* `Singularity.Monomialization.IsExtension.eq_of_surjective`: if `K → L` is onto, then `v` has at most one extension to `L`.
* `Singularity.Monomialization.IsHenselian.of_surjective`: if `K → L` is onto and `w` extends `v` and is henselian, then `v` is henselian.
* `Singularity.Monomialization.IsAlgebraicallyMaximal.isHenselian`: Proposition 4.6.7(a), from the named input `HenselizationProperties`.
* `Singularity.Monomialization.IsDefectless.isAlgebraicallyMaximal`: Proposition 4.6.7(b).
* `Singularity.Monomialization.isAlgebraicallyMaximal_of_charZero`: the remark after Proposition 4.6.7. A henselian field with residue field of characteristic `0` is algebraically maximal, from the named input `RamificationTheory` of Theorem 4.5.3.

## The proof

The proof is the book's. For (a), let `(K^h, v^h)` be as in the named input. It is algebraic and immediate over `K`, so `K^h = K`, and `K` is henselian since `K^h` is. Here `K^h = K` means that `K → K^h` is onto, and the uniqueness of extensions is moved from `K^h` to `K` along this map: an algebraic extension `M` of `K` is an algebraic extension of `K^h`, and the extensions of `v` to `M` all restrict to `v^h`, since `v` has only one extension to `K^h`.

For (b), let `(L, w) / (K, v)` be algebraic and immediate, and let `a ∈ L`. Then `K(a) / K` is finite, and it is immediate, by Proposition 4.4.5 (`ramificationIndex_mul` and `inertiaDegree_mul`) for `K ⊆ K(a) ⊆ L`. Since `K` is defectless, `[K(a) : K] = d e f = 1`, so `a ∈ K`.

## Choices

`IsDefectless V` asks that every finite extension of `K` be defectless, without asking that `K` be henselian. Part (b) holds in this form: the proof does not use that `K` is henselian.
-/

open IsLocalRing

universe u

namespace Singularity.Monomialization

/-- The properties of the henselization of **Definition 4.5.1** that Proposition 4.6.7(a) uses: every valued field `(K, v)` has an algebraic extension `(K^h, v^h)` that is immediate and henselian. The book cites them [EP, Section 5.2]. The henselization is `Singularity.henselizationOver` inside a fixed field, and it is shown there to be henselian in the sense of Hensel's lemma, but its immediacy and the uniqueness of the extensions of `v^h` are not proved in general. This is a definition of a proposition. -/
def HenselizationProperties : Prop :=
  ∀ (K : Type u) [Field K] (V : ValuationSubring K), ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
    (W : ValuationSubring L), Algebra.IsAlgebraic K L ∧ IsExtension V W ∧ IsImmediate K W ∧
      IsHenselian W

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

/-- **Proposition 4.6.7(a).** Every algebraically maximal field is henselian, given the named input `HenselizationProperties`. The henselization `K^h` is algebraic and immediate over `K`, so `K^h = K`, and `K^h` is henselian. -/
theorem IsAlgebraicallyMaximal.isHenselian (hH : HenselizationProperties.{u})
    (hV : IsAlgebraicallyMaximal V) : IsHenselian V := by
  obtain ⟨L, _, _, W, hL, hW, hWi, hWh⟩ := hH K V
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
