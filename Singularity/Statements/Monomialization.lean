/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.RankOne
import Singularity.Statements.Embedded
import Singularity.Statements.FFinite
import Singularity.Statements.FunctionField

/-!
# Rank one local monomialization

This file states Statement M of the proof: local monomialization of rank one valuations of function fields. Let `K` be a function field of transcendence degree at most `n` over `k`, let `V` be a valuation ring of `K` of rank one that contains `k`, let `A ⊆ V` be an affine model of `K`, and let `Ψ` be a finite set of non-zero elements of `K`. Then there is an affine model `B` of `K` with `A ⊆ B ⊆ V` whose local ring `R` at the center of `V` is regular and has a regular system of parameters in which every element of `Ψ` is a unit times a Laurent monomial.

The statement is used for F-finite ground fields `k`. Over a perfect ground field it is a special case, because a perfect field is F-finite.

## Main definitions

* `RankOneMonomializationOver k n`: Statement M over the field `k`, for function fields of transcendence degree at most `n`.
* `RankOneMonomializationRatRankOver k n`: the form of Statement M in the book, where the monomials involve only `rr(V)` members of the regular system of parameters.
* `RankOneMonomializationFFiniteInDim p n`: Statement M over every F-finite field of characteristic `p`.
* `RankOneMonomializationPerfectInDim p n`: Statement M over every perfect field of characteristic `p`.
* `QuestionMonomializationFFinite p n`: Question 25.2.4, Statement M in the form of the book over the F-finite fields of characteristic `p` that are not finitely generated over a perfect subfield.

## The choices

The valuation ring has rank one in the sense of Mathlib (`Valuation.RankOne`): its value group embeds into the positive reals, and the valuation is not trivial. A trivial valuation has the generic point as its center, where the statement holds with `B = A`, so nothing is lost.

The monomial is a Laurent monomial: the exponents are integers, and the elements of `Ψ` need not lie in `R`.

The book (Statement M, node SG0V10010H) asks for a Laurent monomial in the first `r = rr(V)` members `x_1, ..., x_r` of the regular system of parameters. This is `RankOneMonomializationRatRankOver`, where these members form a subset `t` of `s` with `rr(V)` elements; the rational rank `rr(V)` is the dimension over `ℚ` of `ℚ ⊗[ℤ] Γ_V`. `RankOneMonomializationOver` is the weaker consequence that allows a monomial in all members of `s`, which is all that Chapters 8 to 12 use (`RankOneMonomializationRatRankOver.rankOneMonomializationOver`).

Part IV proves Statement M over a perfect field from Statements O, X and T (Theorem 17.5.1), and over a field finitely generated over a perfect field by the shift (Theorem 17.6.3 and Corollary 17.6.4). Over the other F-finite fields, such as `𝔽_p((t))`, it is open even under these Statements (Remark 17.6.5), and the book records it as Question 25.2.4 (`QuestionMonomializationFFinite`). A field `k` is finitely generated over a perfect subfield when some subfield `F` of `k` is a perfect field and `k` is a function field over `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open TensorProduct

namespace Singularity

/-- Statement M over the field `k`, for function fields of transcendence degree at most `n`.

Let `K` be a function field over `k` with `trdeg_k K ≤ n`, `V` a rank one valuation ring of `K` that contains `k`, `A ⊆ V` an affine model of `K`, and `Ψ` a finite set of non-zero elements of `K`. Then there are an affine model `B` of `K` with `A ⊆ B ⊆ V`, and the local ring `R` of `B` at the center of `V`, such that `R` is a regular local ring with a regular system of parameters `s`, and every `ψ` in `Ψ` is a unit of `R` times a product of integer powers of the members of `s`. -/
def RankOneMonomializationOver (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K ≤ n →
    ∀ (V : ValuationSubring K), Nonempty V.valuation.RankOne → (∀ c : k, algebraMap k K c ∈ V) →
      ∀ (A : Subalgebra k K), IsAffineModel A → (∀ a ∈ A, a ∈ V) →
        ∀ (Ψ : Finset K), (∀ ψ ∈ Ψ, ψ ≠ 0) →
          ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
            (R : Set K) = centerLocalRing V B ∧
            ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
              ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x

/-- Statement M over the field `k` in the form of the book, for function fields of transcendence degree at most `n`.

It is `RankOneMonomializationOver k n` with a stronger conclusion: there is a subset `t` of the regular system of parameters `s` with `rr(V)` elements, the rational rank of `V`, such that every `ψ` in `Ψ` is a unit of `R` times a product of integer powers of the members of `t`. -/
def RankOneMonomializationRatRankOver (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K ≤ n →
    ∀ (V : ValuationSubring K), Nonempty V.valuation.RankOne → (∀ c : k, algebraMap k K c ∈ V) →
      ∀ (A : Subalgebra k K), IsAffineModel A → (∀ a ∈ A, a ∈ V) →
        ∀ (Ψ : Finset K), (∀ ψ ∈ Ψ, ψ ≠ 0) →
          ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
            (R : Set K) = centerLocalRing V B ∧
            ∃ (_ : IsRegularLocalRing R) (s t : Finset R), IsRegularSystemOfParameters s ∧
              t ⊆ s ∧ (t.card : Cardinal) = Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ∧
              ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ t, (x : K) ^ e x

/-- Statement M in the form of the book implies the weaker form, with a monomial in all members of the regular system of parameters. -/
theorem RankOneMonomializationRatRankOver.rankOneMonomializationOver {k : Type u} [Field k]
    {n : ℕ} (h : RankOneMonomializationRatRankOver k n) : RankOneMonomializationOver k n := by
  intro K _ _ hK htr V hV hkV A hA hAV Ψ hΨ
  obtain ⟨B, R, hAB, hB, hBV, hR, hreg, s, t, hs, hts, -, hψ⟩ := h K hK htr V hV hkV A hA hAV Ψ hΨ
  refine ⟨B, R, hAB, hB, hBV, hR, hreg, s, hs, fun ψ hψΨ => ?_⟩
  obtain ⟨w, e, rfl⟩ := hψ ψ hψΨ
  classical
  refine ⟨w, fun x => if x ∈ t then e x else 0, congrArg _ ?_⟩
  refine (Finset.prod_congr rfl fun x hx => ?_).trans (Finset.prod_subset hts fun x _ hx => ?_)
  · simp [hx]
  · simp [hx]

/-- Statement M over every F-finite field of characteristic `p`, for function fields of transcendence degree at most `n`. -/
def RankOneMonomializationFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → RankOneMonomializationOver k n

/-- Statement M over every perfect field of characteristic `p`, for function fields of transcendence degree at most `n`. -/
def RankOneMonomializationPerfectInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], RankOneMonomializationOver k n

/-- Statement M in the form of the book in transcendence degree at most `n` gives it in transcendence degree at most `m` for `m ≤ n`. -/
theorem RankOneMonomializationRatRankOver.mono {k : Type u} [Field k] {m n : ℕ}
    (h : RankOneMonomializationRatRankOver k n) (hmn : m ≤ n) :
    RankOneMonomializationRatRankOver k m :=
  fun K _ _ hK htr => h K hK (htr.trans (by exact_mod_cast hmn))

/-- **Question 25.2.4** (Statement M over F-finite fields), for function fields of transcendence degree at most `n`. Let `k` be an F-finite field of characteristic `p` that is not finitely generated over any perfect subfield, for instance `k = 𝔽_p((s))`. Does `M_n(k)` hold, in the form of the book?

The book asks it for `n ≥ 3`; for `n ≤ 2` Statement M holds over every field (Propositions 22.3.1 and 22.3.2). A field finitely generated over a perfect subfield is reached by Corollary 17.6.4, so with Statements O, X and T over perfect fields this question is all that the field `monomialization` of `PatchedKernelsInDim` still needs (Remark 17.6.5). -/
def QuestionMonomializationFFinite (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    (∀ F : Subfield k, PerfectField F → ¬ IsFunctionField F k) →
      RankOneMonomializationRatRankOver k n

/-- Statement M over F-finite fields gives Statement M over perfect fields. -/
theorem RankOneMonomializationFFiniteInDim.perfect {p n : ℕ} [Fact p.Prime]
    (h : RankOneMonomializationFFiniteInDim.{u} p n) : RankOneMonomializationPerfectInDim.{u} p n :=
  fun k _ _ _ => h k (isFFiniteField_of_perfectRing k p)

end Singularity
