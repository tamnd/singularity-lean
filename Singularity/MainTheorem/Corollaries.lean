/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.Conditional

/-!
# Corollaries of the main theorem

This file proves Corollaries 22.2.1 and 22.2.2 of Volume 10, log resolution and monomial principalization by one blowup, under the hypotheses of Theorem 22.1.1. Each follows from a conclusion of Theorem 22.1.1 applied to a pair `(X, B)` whose boundary `B` is a finite union of closed nowhere dense sets that contains the singular locus.

## Main results

* `IsStrongResolutionOfPair.exists_isIso_compl`: a strong resolution of `(X, B)` is an isomorphism over `X ∖ B`.
* `ResolutionConclusionsOver.logResolution`, `logResolution_of_statements`: Corollary 22.2.1.
* `ResolutionConclusionsOver.monomialPrincipalization`, `monomialPrincipalization_of_statements`: Corollary 22.2.2.

## The choices

A closed nowhere dense subset `E` of `X` is a closed set `E : TopologicalSpace.Closeds X` with `interior E = ∅`. In a Noetherian scheme this says that `E` contains no generic point of an irreducible component, the definition of the book.

The corollaries carry the hypotheses of `resolution_of_statements`: the hypotheses `MainInputsOver p n k` of the book, and the two inputs that the book proves and the main line does not prove yet, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` and the openness of regular loci over fields. As there, `k` may be any field.

The blowup `Bl_J X → X` of the book is projective. `IsBlowup` does not give properness, so the corollaries state properness separately.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- A strong resolution `π` of a pair `(X, B)` is an isomorphism over the complement of `B`, since it is one over the complement of its center, which lies in `B` (Proposition 8.1.4(1)). -/
theorem IsStrongResolutionOfPair.exists_isIso_compl {X W : Scheme.{u}} [IsLocallyNoetherian X]
    {π : W ⟶ X} {J B : X.IdealSheafData} (h : IsStrongResolutionOfPair π J B) :
    ∃ U : X.Opens, (U : Set X) = (B.support : Set X)ᶜ ∧ IsIso (π ∣_ U) := by
  have := h.isBlowup.isIso_restrict_supportCompl
  refine ⟨⟨_, B.support.isClosed.isOpen_compl⟩, rfl, ?_⟩
  exact Reduction.isIso_restrict_of_le π (U := supportCompl J)
    (Set.compl_subset_compl.2 h.support_subset)

namespace ResolutionConclusionsOver

variable {n : ℕ} {k : Type u} [Field k]

/-- Corollary 22.2.1 from the conclusions of Theorem 22.1.1 over `k`. The set `B = Sing X ∪ E` is closed and nowhere dense and contains `Sing X`, so the pair `(X, B)` has a strong resolution `J`. Its center contains `Sing X` by Proposition 8.1.4(3), and it is an isomorphism over `X ∖ B` by Proposition 8.1.4(1). -/
theorem logResolution (h : ResolutionConclusionsOver n k) (hopen : RegularLocusOpenOverFields.{u})
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n)
    (E : TopologicalSpace.Closeds X) (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (regularLocus X)ᶜ ⊆ (J.support : Set X) ∧ (J.support : Set X) ⊆ (regularLocus X)ᶜ ∪ E ∧
        IsBlowup σ J ∧ IsRegularScheme W ∧ IsProper σ ∧
          (∃ U : X.Opens, (U : Set X) = ((regularLocus X)ᶜ ∪ E)ᶜ ∧ IsIso (σ ∣_ U)) ∧
            ∃ D : W.IdealSheafData, (D.support : Set W) = σ.base ⁻¹' ((regularLocus X)ᶜ ∪ E) ∧
              IsSncDivisor D := by
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have : IsReduced X := IsVariety.reduced (f := f)
  have := Reduction.isNoetherian_of_isVariety f
  let Z : TopologicalSpace.Closeds X :=
    ⟨(regularLocus X)ᶜ ∪ E, (hopen k X f).isClosed_compl.union E.isClosed⟩
  have hB : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) = (regularLocus X)ᶜ ∪ E := by
    simp [Z]
  have hint : interior ((regularLocus X)ᶜ ∪ (E : Set X)) = ∅ := by
    rw [Set.union_comm, interior_union_isClosed_of_interior_empty E.isClosed
      (interior_compl_regularLocus_of_isReduced X), hE]
  obtain ⟨W, σ, J, hJ⟩ := h.oneBlowup X f hX _ (hB ▸ Set.subset_union_left) (hB ▸ hint)
  obtain ⟨E', hE', hsnc⟩ := hJ.snc
  obtain ⟨U, hU, hiso⟩ := hJ.exists_isIso_compl
  exact ⟨W, σ, J, hJ.compl_regularLocus_subset, hB ▸ hJ.support_subset, hJ.isBlowup, hJ.regular,
    hJ.proper, ⟨U, hB ▸ hU, hiso⟩, E', hB ▸ hE', hsnc⟩

/-- Corollary 22.2.2 from the conclusions of Theorem 22.1.1 over `k`. The set `B = V(I) ∪ E ∪ Sing X` is closed and nowhere dense and contains `Sing X`, so conclusion (3) of Theorem 22.1.1 for the pair `(X, B)` and the ideal `I` gives the blowup, and it is an isomorphism over `X ∖ B` by Proposition 8.1.4(1). -/
theorem monomialPrincipalization (h : ResolutionConclusionsOver n k)
    (hopen : RegularLocusOpenOverFields.{u}) (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsVariety X f] (hX : topologicalKrullDim X ≤ n) (I : X.IdealSheafData)
    (hI : interior (I.support : Set X) = ∅)
    (E : TopologicalSpace.Closeds X) (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (J.support : Set X) ⊆ (I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ ∧ IsBlowup σ J ∧
        IsRegularScheme W ∧ IsProper σ ∧
          (∃ U : X.Opens, (U : Set X) = ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ)ᶜ ∧
            IsIso (σ ∣_ U)) ∧ IsInvertibleInverseImage σ I ∧
            ∃ D : W.IdealSheafData,
              (D.support : Set W) = σ.base ⁻¹' ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ) ∧
                IsSncDivisor D ∧ ∀ w : W, IsMonomialIn (stalkIdeal D w) (pullbackIdealAt σ I w) := by
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have : IsReduced X := IsVariety.reduced (f := f)
  have := Reduction.isNoetherian_of_isVariety f
  let Z : TopologicalSpace.Closeds X := ⟨(I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ,
    (I.support.isClosed.union E.isClosed).union (hopen k X f).isClosed_compl⟩
  have hB : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) =
      (I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ := by
    simp [Z]
  have hint : interior ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty (I.support.isClosed.union E.isClosed)
      (interior_compl_regularLocus_of_isReduced X),
      interior_union_isClosed_of_interior_empty I.support.isClosed hE, hI]
  obtain ⟨W, σ, J, hJ, hinv, D, hD, hsnc, hmono⟩ := h.monomial X f hX _
    (hB ▸ Set.subset_union_right) (hB ▸ hint) I
    (hB ▸ Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨U, hU, hiso⟩ := hJ.exists_isIso_compl
  exact ⟨W, σ, J, hB ▸ hJ.support_subset, hJ.isBlowup, hJ.regular, hJ.proper, ⟨U, hB ▸ hU, hiso⟩,
    hinv, D, hB ▸ hD, hsnc, hmono⟩

end ResolutionConclusionsOver

/-- Corollary 22.2.1, log resolution. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Let `X` be a reduced separated scheme of finite type over `k` with `dim X ≤ n`, and let `E ⊆ X` be a closed nowhere dense subset. Then there is a coherent ideal `J` with `Sing X ⊆ V(J) ⊆ Sing X ∪ E` such that, with `σ : W = Bl_J X → X`, the scheme `W` is regular, `σ` is an isomorphism over `X ∖ (Sing X ∪ E)`, and `σ⁻¹(Sing X ∪ E)` is an snc divisor of `W`.

As in `resolution_of_statements`, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`) and the openness of regular loci over fields (`hopen`) are named hypotheses, and `k` may be any field. -/
theorem logResolution_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputsOver p n k)
    (hopen : RegularLocusOpenOverFields.{u}) (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsVariety X f] (hX : topologicalKrullDim X ≤ n) (E : TopologicalSpace.Closeds X)
    (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (regularLocus X)ᶜ ⊆ (J.support : Set X) ∧ (J.support : Set X) ⊆ (regularLocus X)ᶜ ∪ E ∧
        IsBlowup σ J ∧ IsRegularScheme W ∧ IsProper σ ∧
          (∃ U : X.Opens, (U : Set X) = ((regularLocus X)ᶜ ∪ E)ᶜ ∧ IsIso (σ ∣_ U)) ∧
            ∃ D : W.IdealSheafData, (D.support : Set W) = σ.base ⁻¹' ((regularLocus X)ᶜ ∪ E) ∧
              IsSncDivisor D :=
  (resolution_of_statements k h hin hopen).logResolution hopen X f hX E hE

/-- Corollary 22.2.2, monomial principalization. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Let `X` be a reduced separated scheme of finite type over `k` with `dim X ≤ n`, let `I` be a coherent ideal with `V(I)` nowhere dense, and let `E ⊆ X` be a closed nowhere dense subset, possibly empty. Put `B = V(I) ∪ E ∪ Sing X`. Then there is a coherent ideal `J` with `V(J) ⊆ B` such that, with `σ : W = Bl_J X → X` and `D = σ⁻¹(B)`:

1. `W` is regular, `D` is an snc divisor, and `σ` is an isomorphism over `X ∖ B`;
2. `I 𝒪_W` is invertible, and for every `w ∈ W` there are a regular system of parameters `z_1, …, z_d` of `𝒪_{W,w}`, an integer `0 ≤ r ≤ d` and integers `a_1, …, a_r ≥ 0` such that `𝓘_{D,w} = (z_1 ⋯ z_r)` and `I 𝒪_{W,w} = (z_1^{a_1} ⋯ z_r^{a_r})`.

The divisor `D` is an ideal sheaf on `W` with support `σ⁻¹(B)`, and clause 2 is `IsMonomialIn` at every point. As in `resolution_of_statements`, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`) and the openness of regular loci over fields (`hopen`) are named hypotheses, and `k` may be any field. -/
theorem monomialPrincipalization_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputsOver p n k)
    (hopen : RegularLocusOpenOverFields.{u}) (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsVariety X f] (hX : topologicalKrullDim X ≤ n) (I : X.IdealSheafData)
    (hI : interior (I.support : Set X) = ∅) (E : TopologicalSpace.Closeds X)
    (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (J.support : Set X) ⊆ (I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ ∧ IsBlowup σ J ∧
        IsRegularScheme W ∧ IsProper σ ∧
          (∃ U : X.Opens, (U : Set X) = ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ)ᶜ ∧
            IsIso (σ ∣_ U)) ∧ IsInvertibleInverseImage σ I ∧
            ∃ D : W.IdealSheafData,
              (D.support : Set W) = σ.base ⁻¹' ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ) ∧
                IsSncDivisor D ∧ ∀ w : W, IsMonomialIn (stalkIdeal D w) (pullbackIdealAt σ I w) :=
  (resolution_of_statements k h hin hopen).monomialPrincipalization hopen X f hX I hI E hE

end Singularity
