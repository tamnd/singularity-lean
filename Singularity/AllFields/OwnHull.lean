/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.FUExamples
import Singularity.AllFields.PClosure
import Singularity.AllFields.RegularMap

/-!
# Own-hull fields

Definition 23.3.1, Proposition 23.3.2 and Theorem 23.3.7 of Volume 10 of the handbook. A field `K` of characteristic `p` is an own-hull field if `K = C_K(S)` for some finite subset `S` of `K`. By Proposition 23.3.2 the passage from F-finite fields to all fields reduces to these fields, and by Theorem 23.3.7 to those of infinite `p`-degree.

## Main definitions

* `IsOwnHull p K`: some finite subset of `K` has the whole field `K` as its separable hull.

## Main results

* `sepHull_sepHull`: Proposition 23.1.7(c), `C_{C_K(S)}(S) = C_K(S)`.
* `isOwnHull_sepHull`, `countable_sepHull_finset`: Proposition 23.3.2(a), the hull of a finite set is a countable own-hull field.
* `resolution_of_sepHull`: Proposition 23.3.2(b). If `Res_n(C_K(S))` holds for every finite `S ⊆ K`, then `Res_n(K)` holds.
* `isFU_iff_isFFiniteField_of_isOwnHull`: Proposition 23.3.2(c). An own-hull field is in class (FU) if and only if it is F-finite.
* `resolution_of_ownHull`: Proposition 23.3.2(d). `Res_n` for every own-hull field of characteristic `p` gives `Res_n` for every field of characteristic `p`.
* `resolution_iff_ownHull_infinite`: Theorem 23.3.7. If `Res_n` holds over every F-finite field of characteristic `p`, then it holds over every field of characteristic `p` if and only if it holds over every own-hull field of characteristic `p` of infinite `p`-degree.

## The proof

Proposition 23.1.7(c) follows the book: a subfield `D` of `C = C_K(S)` that contains `S` and over which `C` is separable is separably placed in `K` by Lemma 23.1.2(b) (`PreservesPIndep.trans`), so it contains `C`. Parts (b) and (d) of Proposition 23.3.2 run the proof of Theorem 23.2.2 with the hull `C_K(S)` in place of an F-finite subfield, so they take the same hypotheses from Appendix A.6.

The last sentence of Theorem 23.3.7, that `C_K({s, a₀})` of Theorem 23.3.3 is an own-hull field of infinite `p`-degree, is `exists_isOwnHull_not_isFFiniteField` in `Singularity/AllFields/OutsideFU.lean`, which imports this file.
-/

open AlgebraicGeometry CategoryTheory Limits Singularity.Algebra.MacLaneCriterion

universe u

namespace Singularity

/-- The field `K` is an **own-hull field** (Definition 23.3.1): `K = C_K(S)` for some finite subset `S ⊆ K`. -/
def IsOwnHull (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ S : Finset K, sepHull p (S : Set K) = ⊤

variable {p n : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p]

/-- **The hull is its own hull** (Proposition 23.1.7(c)). The hull of `S` in the field `C_K(S)` is all of `C_K(S)`. -/
theorem sepHull_sepHull (S : Set K) :
    sepHull p (Subtype.val ⁻¹' S : Set (sepHull p S)) = ⊤ := by
  set C := sepHull p S
  refine eq_top_iff.2 fun x _ => Subfield.mem_sInf.2 fun D hD => ?_
  have : IsScalarTower D C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hDK : IsSeparablyPlaced p (D.map C.subtype) :=
    PreservesPIndep.isSeparablyPlaced
      (D.toSubring.equivMapOfInjective C.subtype Subtype.val_injective) (fun _ => rfl)
      (PreservesPIndep.trans (E := C) hD.2 (sepHull_spec S).1.2)
  obtain ⟨z, hz, hzx⟩ := Subfield.mem_map.1 <| sepHull_le
    (fun y hy => Subfield.mem_map.2 ⟨⟨y, subset_sepHull S hy⟩, hD.1 hy, rfl⟩) hDK x.2
  exact (Subtype.ext hzx : z = x) ▸ hz

/-- **Hulls are own-hull fields** (Proposition 23.3.2(a)). For a finite `S ⊆ K`, the hull `C_K(S)` is an own-hull field. -/
theorem isOwnHull_sepHull (S : Finset K) : IsOwnHull p (sepHull p (S : Set K)) := by
  classical
  exact ⟨S.preimage Subtype.val Subtype.val_injective.injOn, by
    rw [Finset.coe_preimage]
    exact sepHull_sepHull _⟩

omit [Fact p.Prime] [CharP K p] in
/-- **Hulls are countable** (Proposition 23.3.2(a)). For a finite `S ⊆ K`, the hull `C_K(S)` is countable, by Proposition 23.1.7(b) (`countable_sepHull`). -/
theorem countable_sepHull_finset (S : Finset K) : Countable (sepHull p (S : Set K)) :=
  (countable_sepHull S.finite_toSet.countable).to_subtype

/-- **Resolution from the hulls** (Proposition 23.3.2(b)). If `Res_n(C_K(S))` holds for every finite `S ⊆ K`, then `Res_n(K)` holds. Appendices A.6.1, A.6.2 and A.6.4, used for Proposition 23.1.3, are the hypotheses `hmod`, `hsep` and `hdim`, and Appendices A.6.3 and A.6.5, used for Theorem 23.1.4, are the hypotheses `hreg` and `hbl`. -/
theorem resolution_of_sepHull (hmod : SchemeOverFilteredUnion.{u})
    (hsep : FpqcDescentSeparated.{u}) (hdim : KrullDimBaseChangeField.{u})
    (hreg : SeparableGeometricallyRegular.{u}) (hbl : BlowupFlatBaseChange.{u})
    (hres : ∀ S : Finset K, ResolutionOver n (sepHull p (S : Set K))) : ResolutionOver n K := by
  intro X f _ hX
  obtain ⟨S, hS⟩ := exists_model_over_subfield hmod X f
  obtain ⟨X₀, f₀, q, _, _, hq⟩ := hS (sepHull p (S : Set K)) (subset_sepHull _)
  obtain ⟨_, hdim₀⟩ := isVariety_of_isPullback_specOfSubfield hdim hsep hq
  obtain ⟨W₀, π₀, J₀, hJ₀⟩ := hres S X₀ f₀ (hdim₀ ▸ hX)
  exact ⟨_, _, _, strongResolution_baseChange_of_separable hreg hbl (sepHull_spec _).1.2 hq hJ₀
    (IsPullback.of_hasPullback π₀ q)⟩

/-- **Own-hull fields in class (FU)** (Proposition 23.3.2(c)). An own-hull field is in class (FU) if and only if it is F-finite. -/
theorem isFU_iff_isFFiniteField_of_isOwnHull (hK : IsOwnHull p K) :
    IsFU p K ↔ IsFFiniteField K p := by
  obtain ⟨S, hS⟩ := hK
  refine ⟨fun h => ?_, isFU_of_fFinite⟩
  have hF := isFU_iff_sepHull_fFinite.1 h S
  rw [hS] at hF
  exact isFFiniteField_top_iff.1 hF

/-- **Reduction to own-hull fields** (Proposition 23.3.2(d)). If `Res_n(E)` holds for every own-hull field `E` of characteristic `p`, then `Res_n(K)` holds for every field `K` of characteristic `p`. The hypotheses `hmod`, `hsep`, `hdim`, `hreg` and `hbl` are those of `resolution_of_sepHull`. -/
theorem resolution_of_ownHull (hmod : SchemeOverFilteredUnion.{u})
    (hsep : FpqcDescentSeparated.{u}) (hdim : KrullDimBaseChangeField.{u})
    (hreg : SeparableGeometricallyRegular.{u}) (hbl : BlowupFlatBaseChange.{u})
    (hres : ∀ (E : Type u) [Field E] [CharP E p], IsOwnHull p E → ResolutionOver n E)
    (K : Type u) [Field K] [CharP K p] : ResolutionOver n K :=
  resolution_of_sepHull hmod hsep hdim hreg hbl fun S => hres _ (isOwnHull_sepHull S)

/-- **The exact gap** (Theorem 23.3.7). Assume `Res_n(k)` for every F-finite field `k` of characteristic `p`. Then `Res_n(K)` holds for every field `K` of characteristic `p` if and only if it holds for every own-hull field `K` of characteristic `p` with `[K : K^p] = ∞`, which is a positive answer to Question 23.3.8 (`QuestionOwnHull`). The hypotheses `hmod`, `hsep`, `hdim`, `hreg` and `hbl` are those of `resolution_of_sepHull`. -/
theorem resolution_iff_ownHull_infinite (hmod : SchemeOverFilteredUnion.{u})
    (hsep : FpqcDescentSeparated.{u}) (hdim : KrullDimBaseChangeField.{u})
    (hreg : SeparableGeometricallyRegular.{u}) (hbl : BlowupFlatBaseChange.{u})
    (hF : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → ResolutionOver n k) :
    (∀ (K : Type u) [Field K] [CharP K p], ResolutionOver n K) ↔
      ∀ (K : Type u) [Field K] [CharP K p], IsOwnHull p K → ¬ IsFFiniteField K p →
        ResolutionOver n K := by
  refine ⟨fun h K _ _ _ _ => h K, fun h => resolution_of_ownHull hmod hsep hdim hreg hbl ?_⟩
  intro E _ _ hE
  by_cases hEF : IsFFiniteField E p
  exacts [hF E hEF, h E hE hEF]

end Singularity
