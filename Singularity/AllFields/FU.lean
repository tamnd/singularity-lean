/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.FieldOfDefinition
import Singularity.AllFields.SeparableDescent
import Singularity.MainTheorem.Conditional

/-!
# The class (FU)

Definition 23.2.1 and Theorem 23.2.2 of Volume 10 of the handbook, which are Definition 1.6.2 and Theorem 1.6.6. A field `K` of characteristic `p` is in class (FU) if every finite subset of `K` lies in an F-finite subfield `K₀` of `K` such that `K / K₀` is separable. Theorem 23.2.2 resolves singularities over every field of this class from resolution over F-finite fields.

## Main definitions

* `IsFU p K`: the field `K` is in class (FU).

## Main results

* `resolution_of_FU`: Theorem 23.2.2(a). If `Res_n(k)` holds for every F-finite subfield `k` of a field `K` of class (FU) over which `K` is separable, then `Res_n(K)` holds.
* `resolution_of_FU_of_statements`: Theorem 23.2.2(b). The same conclusion from the hypotheses of Theorem 22.1.1 for each such `k`.

## The proof

The proof of the book uses Proposition 23.1.3 and Theorem 23.1.4. Proposition 23.1.3 is `exists_model_over_subfield` and `isVariety_of_isPullback_specOfSubfield` of `Singularity/AllFields/FieldOfDefinition.lean`, which take Appendices A.6.1, A.6.2 and A.6.4 as hypotheses. Theorem 23.1.4 is `isVariety_baseChange_of_separable` and `strongResolution_baseChange_of_separable` of `Singularity/AllFields/SeparableDescent.lean`, which take Appendices A.6.3, A.6.4 and A.6.5 as hypotheses. Part (b) uses Theorem 22.1.1(2) in the conditional form `resolution_of_statements`, so it also takes Steps 1 to 5 of the proof of Theorem 12.3.1 over each `k` as a hypothesis, as that theorem does.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

/-- The field `K` is in **class (FU)** (Definition 23.2.1): every finite subset `S ⊆ K` lies in an F-finite subfield `K₀ ⊆ K` that is separably placed in `K`. -/
def IsFU (p : ℕ) (K : Type*) [Field K] [ExpChar K p] : Prop :=
  ∀ S : Finset K, ∃ K₀ : Subfield K, (S : Set K) ⊆ K₀ ∧ IsFFiniteField K₀ p ∧ IsSeparablyPlaced p K₀

variable {p n : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p]

/-- **Resolution over fields of class (FU)** (Theorem 23.2.2(a)). Let `K` be a field of characteristic `p` in class (FU). If `Res_n(k)` holds for every F-finite subfield `k ⊆ K` such that `K / k` is separable, then `Res_n(K)` holds. Appendices A.6.1, A.6.2 and A.6.4, used for Proposition 23.1.3, are the hypotheses `hmod`, `hsep` and `hdim`, and Appendices A.6.3 and A.6.5, used for Theorem 23.1.4, are the hypotheses `hreg` and `hbl`. -/
theorem resolution_of_FU (hmod : SchemeOverFilteredUnion.{u}) (hsep : FpqcDescentSeparated.{u})
    (hdim : KrullDimBaseChangeField.{u}) (hreg : SeparableGeometricallyRegular.{u})
    (hbl : BlowupFlatBaseChange.{u}) (hK : IsFU p K)
    (hres : ∀ k : Subfield K, IsFFiniteField k p → IsSeparablyPlaced p k → ResolutionOver n k) :
    ResolutionOver n K := by
  intro X f _ hX
  obtain ⟨S, hS⟩ := exists_model_over_subfield hmod X f
  obtain ⟨K₀, hSK₀, hF, hK₀⟩ := hK S
  obtain ⟨X₀, f₀, q, _, _, hq⟩ := hS K₀ hSK₀
  obtain ⟨_, hdim₀⟩ := isVariety_of_isPullback_specOfSubfield hdim hsep hq
  obtain ⟨W₀, π₀, J₀, hJ₀⟩ := hres K₀ hF hK₀ X₀ f₀ (hdim₀ ▸ hX)
  exact ⟨_, _, _, strongResolution_baseChange_of_separable hreg hbl hK₀ hq hJ₀
    (IsPullback.of_hasPullback π₀ q)⟩

/-- **Resolution over fields of class (FU)** (Theorem 23.2.2(b)). Let `K` be a field of characteristic `p` in class (FU). Assume the hypotheses of Theorem 22.1.1 for `n` and every F-finite subfield `k ⊆ K` such that `K / k` is separable: Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)` and a positive answer to Question 8.4.3, with Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`MainInputsOver p n k` and `OneBlowup.OneBlowupInputsOver p n k`). Then every reduced separated scheme of finite type over `K` of dimension at most `n` has a strong resolution by one blowup. The hypotheses `hmod`, `hsep`, `hdim`, `hreg` and `hbl` are those of `resolution_of_FU`. -/
theorem resolution_of_FU_of_statements (hmod : SchemeOverFilteredUnion.{u})
    (hsep : FpqcDescentSeparated.{u}) (hdim : KrullDimBaseChangeField.{u})
    (hreg : SeparableGeometricallyRegular.{u}) (hbl : BlowupFlatBaseChange.{u}) (hK : IsFU p K)
    (h : ∀ k : Subfield K, IsFFiniteField k p → IsSeparablyPlaced p k →
      MainInputsOver p n k ∧ OneBlowup.OneBlowupInputsOver p n k) :
    ResolutionOver n K := by
  refine resolution_of_FU hmod hsep hdim hreg hbl hK fun k hF hk X f _ hX => ?_
  obtain ⟨W, π, J, -, hJ, -⟩ :=
    (resolution_of_statements k (h k hF hk).1 (h k hF hk).2).resolution X f hX
  exact ⟨W, π, J, hJ⟩

end Singularity
