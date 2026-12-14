/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.LocalUniformizationCells

/-!
# The statement of Target T1: defect 1 with a finitely generated value group

This file states Target T1 of the milestone HR1 as a definition of type `Prop`. Let `k` be an algebraically closed field of characteristic `p`, let `K/k` be a function field of transcendence degree `r + 1`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k` and a value group that is isomorphic to `ℤ ^ r`. Then the rational rank of `V` is `r` and the transcendence defect is 1. Target T1 asks that `V` has local uniformization. The definition is a `Prop`. It is not an axiom. Nothing in this file proves local uniformization. For each prime `p` and each `r`, the statement is proved in `Singularity/Valuation/T1Proof.lean` (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`, #667).

The file proves only easy relations around the statement. The cell `(r, 1)` of `Singularity.LocalUniformizationDefectOneCell` implies the statement, so Target T1 is a sub-case of the cell `(r, 1)`. A finitely generated value group of rational rank `r` is isomorphic to `ℤ ^ r`. For an algebraically closed field `k`, the residue field is `k` if and only if it is algebraic over `k`.

## Main definitions

* `Singularity.LocalUniformizationDefectOneFinitelyGenerated`: the statement of Target T1 for the rational rank `r`, that is for transcendence degree `r + 1`.
* `Singularity.LocalUniformizationDefectOneFinitelyGeneratedFour`: the statement of Target T1 in dimension 4, that is for `r = 3`.

## Main results

* `Singularity.residueTrdeg_eq_zero_of_surjective`: if the map from `k` to the residue field is surjective, then the residue transcendence degree is 0.
* `Singularity.surjective_algebraMap_residueField_iff`: for an algebraically closed field `k`, the map from `k` to the residue field is surjective if and only if the residue transcendence degree is 0.
* `Singularity.nonempty_valueGroup_linearEquiv_fin`: a finitely generated value group of rational rank `r` is isomorphic to `ℤ ^ r`.
* `Singularity.localUniformizationDefectOneFinitelyGenerated_of_defectOneCell`: the cell `(r, 1)` gives the statement of Target T1.
* `Singularity.localUniformizationDefectOneFinitelyGeneratedFour_of_defectOneCell`: the cell `(3, 1)` gives the statement of Target T1 in dimension 4.

## The proof

If the map from `k` to the residue field is surjective, then each element of the residue field is the image of an element of `k`, so it is algebraic over `k`. Thus the residue transcendence degree is 0 (`Singularity.residueTrdeg_eq_zero_iff`). Then a valuation of Target T1 satisfies the hypotheses of the cell `(r, 1)`, and the cell gives local uniformization. The hypothesis that the value group is finitely generated is not used for this step. Conversely, if `k` is algebraically closed and the residue field is algebraic over `k`, then the map from `k` to the residue field is bijective (`IsAlgClosed.algebraMap_bijective_of_isIntegral`).

The value group `Γ` is totally ordered, so it has no torsion. A finitely generated module with no torsion over the principal ideal domain `ℤ` is free (`Module.free_of_finite_type_torsion_free'`). Its rank over `ℤ` is the rational rank `r` (`Singularity.rationalRank_eq_rank_int`), so a basis with `r` elements gives an isomorphism `Γ ≃ ℤ ^ r`.

## The choices

The field `k` is algebraically closed (`IsAlgClosed k`) and has characteristic `p` (`CharP k p`), as in Target T1. The cell `(r, 1)` asks for each field `k` of characteristic `p`, so the new statement is a sub-case of the cell. The function field, the transcendence degree `trdeg_k K = r + 1`, the rank 1 condition `ringKrullDim V = 1` and the rational rank `rationalRank V = r` have the same form as in `Singularity.LocalUniformizationCell`. The conclusion is `HasLocalUniformization k V`, the conclusion of the cell.

The residue field is `k` when the map `algebraMap k (ResidueField V)` is surjective. A ring homomorphism from a field to a nontrivial ring is injective, so this map is then bijective. Surjectivity is the shortest form of this condition. For an algebraically closed field `k` it is equivalent to the condition `residueTrdeg k V = 0` of the cell (`Singularity.surjective_algebraMap_residueField_iff`).

The value group is finitely generated when `Module.Finite ℤ (Additive V.ValueGroupˣ)` holds. This is the form of `Singularity.IsAbhyankarValuation.free_valueGroup`, and the freeness instance of Mathlib uses it. It is equivalent to `AddGroup.FG` by `Module.Finite.iff_addGroup_fg`. A finitely generated group with no torsion and with rational rank `r` is free of rank `r` (`Singularity.nonempty_valueGroup_linearEquiv_fin`). So "finitely generated with rational rank `r`" is the faithful form of "isomorphic to `ℤ ^ r`". The converse is clear: `ℤ ^ r` is finitely generated and has rational rank `r`.

## What is not proved

This file does not prove local uniformization for any valuation. The definition `Singularity.LocalUniformizationDefectOneFinitelyGenerated` is a statement. The proof for a prime `p` is in `Singularity/Valuation/T1Proof.lean` (#667). That proof covers only the valuations of Target T1. Local uniformization of all valuations in positive characteristic and transcendence degree 4 or more is open.

* The literature knows a subclass. Assume that `K` lies in the completion of a subfield `K₀` such that the restriction of the valuation to `K₀` is an Abhyankar valuation. In this complete case Knaf and Kuhlmann [KK09, Theorem 1.5] prove local uniformization. This theorem is not in Lean.
* The other valuations of Target T1, where `K` does not lie in such a completion, are covered by the proof of `Singularity/Valuation/T1Proof.lean`. They are not covered by [KK09].
* The file does not prove that the class of Target T1 contains a valuation for a given `r`.
* The file does not prove that the cell `(r, 1)` follows from Target T1. The cell also contains valuations whose value group is not finitely generated, and fields `k` that are not algebraically closed.

## References

* Volume 9, Section 2.7 of the handbook (the table of the cells of local uniformization).
* Volume 9, Section 3.55 of the handbook (the complete case and the reduction).
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
-/

open IsLocalRing

universe u

namespace Singularity

section Relations

variable {K : Type*} [Field K] {k : Type*} [Field k]

/-- **A residue field equal to `k` is algebraic over `k`.** If the map from `k` to the residue field of `V` is surjective, then each element of the residue field is the image of an element of `k`. So the residue field is algebraic over `k`, and its transcendence degree over `k` is 0. -/
theorem residueTrdeg_eq_zero_of_surjective (V : ValuationSubring K) [Algebra k V]
    (h : Function.Surjective (algebraMap k (ResidueField V))) : residueTrdeg k V = 0 :=
  (residueTrdeg_eq_zero_iff V).mpr ⟨fun x => by
    obtain ⟨a, rfl⟩ := h x
    exact isAlgebraic_algebraMap a⟩

/-- **Over an algebraically closed field, residue field `k` is the same as an algebraic residue field.** Let `k` be algebraically closed. Then the map from `k` to the residue field of `V` is surjective if and only if the residue transcendence degree is 0. An algebraic extension of an algebraically closed field is trivial. -/
theorem surjective_algebraMap_residueField_iff [IsAlgClosed k] (V : ValuationSubring K)
    [Algebra k V] :
    Function.Surjective (algebraMap k (ResidueField V)) ↔ residueTrdeg k V = 0 := by
  refine ⟨residueTrdeg_eq_zero_of_surjective V, fun h => ?_⟩
  have := (residueTrdeg_eq_zero_iff V).mp h
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

/-- **A finitely generated value group of rational rank `r` is `ℤ ^ r`.** The value group of `V` is totally ordered, so it has no torsion. A finitely generated group with no torsion is free over `ℤ`, and its rank is the rational rank `r`. So the additive value group is isomorphic to `Fin r → ℤ` as a module over `ℤ`. -/
theorem nonempty_valueGroup_linearEquiv_fin (V : ValuationSubring K)
    [Module.Finite ℤ (Additive V.ValueGroupˣ)] {r : ℕ} (hr : rationalRank V = r) :
    Nonempty (Additive V.ValueGroupˣ ≃ₗ[ℤ] (Fin r → ℤ)) := by
  have hfr : Module.finrank ℤ (Additive V.ValueGroupˣ) = r :=
    Module.finrank_eq_of_rank_eq (by rw [← rationalRank_eq_rank_int, hr])
  exact ⟨(Module.finBasisOfFinrankEq ℤ _ hfr).equivFun⟩

end Relations

section Statements

/-- **The statement of Target T1 of the milestone HR1**, for the rational rank `r`: let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = r + 1`, and let `V` be a valuation of `K/k` of rank 1 (`dim V = 1`) with residue field `k` (the map from `k` to the residue field is surjective), with a finitely generated value group and with rational rank `r`. Then `V` has local uniformization.

A finitely generated value group of rational rank `r` is isomorphic to `ℤ ^ r` (`Singularity.nonempty_valueGroup_linearEquiv_fin`), so the transcendence defect of `V` is 1. This is a definition of a proposition, not an axiom. For a prime `p` it is proved in `Singularity/Valuation/T1Proof.lean` (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`, #667). The cell `(r, 1)` implies it (`Singularity.localUniformizationDefectOneFinitelyGenerated_of_defectOneCell`). -/
def LocalUniformizationDefectOneFinitelyGenerated (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          Module.Finite ℤ (Additive V.ValueGroupˣ) → rationalRank V = r →
            HasLocalUniformization k V

/-- **The statement of Target T1 in dimension 4**: the statement `Singularity.LocalUniformizationDefectOneFinitelyGenerated` for `r = 3`. The function field has transcendence degree 4 and the value group is isomorphic to `ℤ ^ 3`. This is a definition of a proposition, not an axiom. For a prime `p` it is proved in `Singularity/Valuation/T1Proof.lean` (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds`, #667). -/
def LocalUniformizationDefectOneFinitelyGeneratedFour (p : ℕ) : Prop :=
  LocalUniformizationDefectOneFinitelyGenerated.{u} p 3

end Statements

section Cell

variable {p r : ℕ}

/-- **The cell `(r, 1)` gives the statement of Target T1.** A valuation of Target T1 has residue field `k`, so its residue transcendence degree is 0 (`Singularity.residueTrdeg_eq_zero_of_surjective`). Then it lies in the cell `(r, 1)`. The theorem does not prove the cell or the statement of Target T1. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_defectOneCell
    (h : LocalUniformizationDefectOneCell.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres _ hr
  exact h k K hK htr V hV (residueTrdeg_eq_zero_of_surjective V hres) hr

/-- **The cell `(3, 1)` gives the statement of Target T1 in dimension 4.** The theorem does not prove the cell `(3, 1)`, which is open in positive characteristic. -/
theorem localUniformizationDefectOneFinitelyGeneratedFour_of_defectOneCell
    (h : LocalUniformizationDefectOneCell.{u} p 3) :
    LocalUniformizationDefectOneFinitelyGeneratedFour.{u} p :=
  localUniformizationDefectOneFinitelyGenerated_of_defectOneCell h

end Cell

end Singularity
