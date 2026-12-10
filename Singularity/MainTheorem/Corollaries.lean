/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.Conditional
import Singularity.Reduction.Snc
import Singularity.Scheme.RegularSmooth

/-!
# Corollaries of the main theorem

This file proves Corollaries 22.2.1, 22.2.2 and 22.2.3 of Volume 10, log resolution and monomial principalization by one blowup, and smoothness over perfect fields, under the hypotheses of Theorem 22.1.1. The first two follow from a conclusion of Theorem 22.1.1 applied to a pair `(X, B)` whose boundary `B` is a finite union of closed nowhere dense sets that contains the singular locus. The third holds because a regular scheme of finite type over a perfect field is smooth (`smooth_of_regularLocus_eq_univ`).

## Main definitions

* `IsSmoothWithComponents g D`: the scheme `W` is smooth over `k` along `g`, and so is every irreducible component of the support of `D`.

## Main results

* `IsStrongResolutionOfPair.exists_isIso_compl`: a strong resolution of `(X, B)` is an isomorphism over `X ∖ B`.
* `ResolutionConclusionsOver.logResolution`, `logResolution_of_statements`, `logResolution_of_statements_charP`: Corollary 22.2.1.
* `ResolutionConclusionsOver.monomialPrincipalization`, `monomialPrincipalization_of_statements`, `monomialPrincipalization_of_statements_charP`: Corollary 22.2.2.
* `IsSmoothWithComponents.of_isRegularScheme`: a regular scheme of finite type over a perfect field is smooth, and so are the components of an snc divisor on it.
* `resolution_of_perfect`: Corollary 22.2.3.

## The choices

A closed nowhere dense subset `E` of `X` is a closed set `E : TopologicalSpace.Closeds X` with `interior E = ∅`. In a Noetherian scheme this says that `E` contains no generic point of an irreducible component, the definition of the book.

The corollaries carry the hypotheses of `resolution_of_statements`: the hypotheses `MainInputsOver p n k` of the book, and the input of Theorem 12.3.1 (`OneBlowup.OneBlowupInputs`): the result A.3.4 that the book cites. A.3.2 and A.3.3 ([Kat94, (10.3)]) are proved in characteristic `p` (`katoChartNear`, `katoLogRefinement_of_field`). As there, `k` is F-finite of characteristic `p`. Over a field of characteristic `p` the input of Theorem 12.3.1 is proved (`OneBlowup.OneBlowupInputs.of_charP`), and Corollaries 22.2.1 and 22.2.2 have forms with the suffix `_charP` that take no `hin`.

Corollary 22.2.3 says that in each of the conclusions of Theorem 22.1.1 and Corollaries 22.2.1 and 22.2.2 the scheme `W` is smooth over `k` and every irreducible component of the snc divisor is smooth over `k`. In each of them `W` is regular and proper over a variety, and the divisor has simple normal crossings, and this is all the proof of the book uses. So `resolution_of_perfect` states the conclusions of Theorem 22.1.1, from which Corollaries 22.2.1 and 22.2.2 follow, together with smoothness for every regular `W` proper over a variety over `k` and every snc divisor on it. This form implies the book's. The regularity of the components is Lemma 8.1.2(1) (`isRegularScheme_subscheme_of_isSncDivisor`).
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
theorem logResolution (h : ResolutionConclusionsOver n k) (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsVariety X f] (hX : topologicalKrullDim X ≤ n) (E : TopologicalSpace.Closeds X)
    (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (regularLocus X)ᶜ ⊆ (J.support : Set X) ∧ (J.support : Set X) ⊆ (regularLocus X)ᶜ ∪ E ∧
        IsBlowup σ J ∧ IsRegularScheme W ∧
          (∃ U : X.Opens, (U : Set X) = ((regularLocus X)ᶜ ∪ E)ᶜ ∧ IsIso (σ ∣_ U)) ∧
            ∃ D : W.IdealSheafData, (D.support : Set W) = σ.base ⁻¹' ((regularLocus X)ᶜ ∪ E) ∧
              IsSncDivisor D := by
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have : IsReduced X := IsVariety.reduced (f := f)
  have := Reduction.isNoetherian_of_isVariety f
  let Z : TopologicalSpace.Closeds X :=
    ⟨(regularLocus X)ᶜ ∪ E, (regularLocus_isOpen_of_field X f).isClosed_compl.union E.isClosed⟩
  have hB : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) = (regularLocus X)ᶜ ∪ E := by
    simp [Z]
  have hint : interior ((regularLocus X)ᶜ ∪ (E : Set X)) = ∅ := by
    rw [Set.union_comm, interior_union_isClosed_of_interior_empty E.isClosed
      (interior_compl_regularLocus_of_isReduced X), hE]
  obtain ⟨W, σ, J, hJ⟩ := h.oneBlowup X f hX _ (hB ▸ Set.subset_union_left) (hB ▸ hint)
  obtain ⟨E', hE', hsnc⟩ := hJ.snc
  obtain ⟨U, hU, hiso⟩ := hJ.exists_isIso_compl
  exact ⟨W, σ, J, hJ.compl_regularLocus_subset, hB ▸ hJ.support_subset, hJ.isBlowup, hJ.regular,
    ⟨U, hB ▸ hU, hiso⟩, E', hB ▸ hE', hsnc⟩

/-- Corollary 22.2.2 from the conclusions of Theorem 22.1.1 over `k`. The set `B = V(I) ∪ E ∪ Sing X` is closed and nowhere dense and contains `Sing X`, so conclusion (3) of Theorem 22.1.1 for the pair `(X, B)` and the ideal `I` gives the blowup, and it is an isomorphism over `X ∖ B` by Proposition 8.1.4(1). -/
theorem monomialPrincipalization (h : ResolutionConclusionsOver n k) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) (I : X.IdealSheafData)
    (hI : interior (I.support : Set X) = ∅) (E : TopologicalSpace.Closeds X)
    (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (J.support : Set X) ⊆ (I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ ∧ IsBlowup σ J ∧
        IsRegularScheme W ∧
          (∃ U : X.Opens, (U : Set X) = ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ)ᶜ ∧
            IsIso (σ ∣_ U)) ∧ IsInvertibleInverseImage σ I ∧
            ∃ D : W.IdealSheafData,
              (D.support : Set W) = σ.base ⁻¹' ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ) ∧
                IsSncDivisor D ∧ ∀ w : W, IsMonomialIn (stalkIdeal D w) (pullbackIdealAt σ I w) := by
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have : IsReduced X := IsVariety.reduced (f := f)
  have := Reduction.isNoetherian_of_isVariety f
  let Z : TopologicalSpace.Closeds X := ⟨(I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ,
    (I.support.isClosed.union E.isClosed).union (regularLocus_isOpen_of_field X f).isClosed_compl⟩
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
  exact ⟨W, σ, J, hB ▸ hJ.support_subset, hJ.isBlowup, hJ.regular, ⟨U, hB ▸ hU, hiso⟩,
    hinv, D, hB ▸ hD, hsnc, hmono⟩

end ResolutionConclusionsOver

/-- Corollary 22.2.1, log resolution. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Let `X` be a reduced separated scheme of finite type over `k` with `dim X ≤ n`, and let `E ⊆ X` be a closed nowhere dense subset. Then there is a coherent ideal `J` with `Sing X ⊆ V(J) ⊆ Sing X ∪ E` such that, with `σ : W = Bl_J X → X`, the scheme `W` is regular, `σ` is an isomorphism over `X ∖ (Sing X ∪ E)`, and `σ⁻¹(Sing X ∪ E)` is an snc divisor of `W`.

As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis. -/
theorem logResolution_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputs.{u} p)
    (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n)
    (E : TopologicalSpace.Closeds X) (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (regularLocus X)ᶜ ⊆ (J.support : Set X) ∧ (J.support : Set X) ⊆ (regularLocus X)ᶜ ∪ E ∧
        IsBlowup σ J ∧ IsRegularScheme W ∧
          (∃ U : X.Opens, (U : Set X) = ((regularLocus X)ᶜ ∪ E)ᶜ ∧ IsIso (σ ∣_ U)) ∧
            ∃ D : W.IdealSheafData, (D.support : Set W) = σ.base ⁻¹' ((regularLocus X)ᶜ ∪ E) ∧
              IsSncDivisor D :=
  (resolution_of_statements k hk h hin).logResolution X f hX E hE

/-- Corollary 22.2.1 in characteristic `p`: `logResolution_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem logResolution_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (h : MainInputsOver p n k) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n)
    (E : TopologicalSpace.Closeds X) (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (regularLocus X)ᶜ ⊆ (J.support : Set X) ∧ (J.support : Set X) ⊆ (regularLocus X)ᶜ ∪ E ∧
        IsBlowup σ J ∧ IsRegularScheme W ∧
          (∃ U : X.Opens, (U : Set X) = ((regularLocus X)ᶜ ∪ E)ᶜ ∧ IsIso (σ ∣_ U)) ∧
            ∃ D : W.IdealSheafData, (D.support : Set W) = σ.base ⁻¹' ((regularLocus X)ᶜ ∪ E) ∧
              IsSncDivisor D :=
  logResolution_of_statements k hk h (.of_charP p) X f hX E hE

/-- Corollary 22.2.2, monomial principalization. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Let `X` be a reduced separated scheme of finite type over `k` with `dim X ≤ n`, let `I` be a coherent ideal with `V(I)` nowhere dense, and let `E ⊆ X` be a closed nowhere dense subset, possibly empty. Put `B = V(I) ∪ E ∪ Sing X`. Then there is a coherent ideal `J` with `V(J) ⊆ B` such that, with `σ : W = Bl_J X → X` and `D = σ⁻¹(B)`:

1. `W` is regular, `D` is an snc divisor, and `σ` is an isomorphism over `X ∖ B`;
2. `I 𝒪_W` is invertible, and for every `w ∈ W` there are a regular system of parameters `z_1, …, z_d` of `𝒪_{W,w}`, an integer `0 ≤ r ≤ d` and integers `a_1, …, a_r ≥ 0` such that `𝓘_{D,w} = (z_1 ⋯ z_r)` and `I 𝒪_{W,w} = (z_1^{a_1} ⋯ z_r^{a_r})`.

The divisor `D` is an ideal sheaf on `W` with support `σ⁻¹(B)`, and clause 2 is `IsMonomialIn` at every point. As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis. -/
theorem monomialPrincipalization_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (h : MainInputsOver p n k)
    (hin : OneBlowup.OneBlowupInputs.{u} p) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) (I : X.IdealSheafData)
    (hI : interior (I.support : Set X) = ∅) (E : TopologicalSpace.Closeds X)
    (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (J.support : Set X) ⊆ (I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ ∧ IsBlowup σ J ∧
        IsRegularScheme W ∧
          (∃ U : X.Opens, (U : Set X) = ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ)ᶜ ∧
            IsIso (σ ∣_ U)) ∧ IsInvertibleInverseImage σ I ∧
            ∃ D : W.IdealSheafData,
              (D.support : Set W) = σ.base ⁻¹' ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ) ∧
                IsSncDivisor D ∧ ∀ w : W, IsMonomialIn (stalkIdeal D w) (pullbackIdealAt σ I w) :=
  (resolution_of_statements k hk h hin).monomialPrincipalization X f hX I hI E hE

/-- Corollary 22.2.2 in characteristic `p`: `monomialPrincipalization_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem monomialPrincipalization_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : MainInputsOver p n k) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) (I : X.IdealSheafData)
    (hI : interior (I.support : Set X) = ∅) (E : TopologicalSpace.Closeds X)
    (hE : interior (E : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (σ : W ⟶ X) (J : X.IdealSheafData),
      (J.support : Set X) ⊆ (I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ ∧ IsBlowup σ J ∧
        IsRegularScheme W ∧
          (∃ U : X.Opens, (U : Set X) = ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ)ᶜ ∧
            IsIso (σ ∣_ U)) ∧ IsInvertibleInverseImage σ I ∧
            ∃ D : W.IdealSheafData,
              (D.support : Set W) = σ.base ⁻¹' ((I.support : Set X) ∪ E ∪ (regularLocus X)ᶜ) ∧
                IsSncDivisor D ∧ ∀ w : W, IsMonomialIn (stalkIdeal D w) (pullbackIdealAt σ I w) :=
  monomialPrincipalization_of_statements k hk h (.of_charP p) X f hX I hI E hE

/-- The scheme `W` is smooth over `k` along `g : W ⟶ Spec k`, and every irreducible component of the support of `D`, with its reduced structure, is smooth over `k`. -/
def IsSmoothWithComponents {k : Type u} [Field k] {W : Scheme.{u}} (g : W ⟶ Spec (.of k))
    (D : W.IdealSheafData) : Prop :=
  Smooth g ∧ ∀ Z : TopologicalSpace.Closeds W,
    Maximal (fun Z : Set W => IsIrreducible Z ∧ Z ⊆ D.support) (Z : Set W) →
      Smooth ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ g)

/-- A regular scheme `W` locally of finite type over a perfect field `k` is smooth over `k`, and so is every irreducible component of an snc divisor on `W`, which is regular by Lemma 8.1.2(1) and of finite type over `k`. -/
theorem IsSmoothWithComponents.of_isRegularScheme {k : Type u} [Field k] [PerfectField k]
    {W : Scheme.{u}} (g : W ⟶ Spec (.of k))
    [LocallyOfFiniteType g] (hW : IsRegularScheme W) {D : W.IdealSheafData} (hD : IsSncDivisor D) :
    IsSmoothWithComponents g D := by
  have := LocallyOfFiniteType.isLocallyNoetherian g
  exact ⟨smooth_of_regularLocus_eq_univ W g ((regularLocus_eq_univ_iff W).2 hW), fun Z hZ =>
    smooth_of_regularLocus_eq_univ _ _ ((regularLocus_eq_univ_iff _).2 (isRegularScheme_subscheme_of_isSncDivisor W hD Z hZ))⟩

/-- Corollary 22.2.3, perfect ground fields. Let `k` be a perfect field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Then the conclusions of Theorem 22.1.1 and of Corollaries 22.2.1 and 22.2.2 hold over `k`, and in each of them the scheme `W` is smooth over `k` and every irreducible component of the snc divisor is smooth over `k`.

The first part is `resolution_of_statements`, and Corollaries 22.2.1 and 22.2.2 follow from it by `ResolutionConclusionsOver.logResolution` and `ResolutionConclusionsOver.monomialPrincipalization`. The second part gives smoothness for every regular scheme `W` proper over a variety `X` over `k` and every snc divisor on `W`, so for the `W` and the divisor of each conclusion. As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis, and `k` is F-finite since it is perfect (`isFFiniteField_of_perfectRing`). -/
theorem resolution_of_perfect {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k] [PerfectField k]
    [CharP k p] (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputs.{u} p) :
    ResolutionConclusionsOver n k ∧
      ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] (W : Scheme.{u}) (σ : W ⟶ X)
        [IsProper σ], IsRegularScheme W → ∀ D : W.IdealSheafData, IsSncDivisor D →
          IsSmoothWithComponents (σ ≫ f) D := by
  refine ⟨resolution_of_statements k (isFFiniteField_of_perfectRing k p) h hin,
    fun X f _ W σ _ hW D hD => ?_⟩
  have : LocallyOfFiniteType f := IsVariety.finiteType
  exact .of_isRegularScheme (σ ≫ f) hW hD

end Singularity
