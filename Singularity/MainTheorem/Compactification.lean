/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.Corollaries
import Singularity.Scheme.BlowupVariety
import Singularity.Scheme.ProjBlowupIdeal
import Singularity.Scheme.ProjectiveClosure
import Singularity.Scheme.SmoothRegular
import Singularity.Valuation.NagataScheme

/-!
# A regular compactification

This file proves Corollary 25.1.1 of Volume 10, the regular compactification, and Corollary 25.1.2, smooth projective models and the smooth compactification over perfect fields, under the hypotheses of Theorem 22.1.1. Corollaries 25.1.1 and 25.1.2(b) use Nagata's compactification theorem [Con07, Theorem 4.1], Appendix A.2.7 of the book, for a regular scheme. This file proves that case (`exists_compactification_of_isRegularScheme`) from Nagata's theorem for an integral scheme (`NagataScheme.exists_compactification_of_isIntegral`), so the corollaries have no Nagata hypothesis.

Let `U` be a regular separated scheme of finite type over `k`. Nagata's theorem gives an open immersion `ι : U ⟶ Ū` with `Ū` proper over `k`. The scheme-theoretic image `Z` of `ι` is the closure of `U` with its reduced structure, and `U` is a dense open subscheme of `Z` (`Scheme.Hom.toImage`). So `Z` is a variety, proper over `k`, of the dimension of `U` (`topologicalKrullDim_le_of_dense`), and the complement `E` of `U` is closed, nowhere dense and contains the singular locus of `Z`. Conclusion (1) of Theorem 22.1.1 gives a strong resolution `σ : W ⟶ Z` of the pair `(Z, E)`. It is an isomorphism over `U`, the preimage of `U` is dense, and the preimage of `E` is an snc divisor.

## Main definitions

* `NagataCompactification`: the statement of Nagata's compactification theorem over a field, Appendix A.2.7. It is proved here only for a regular scheme, the case that the corollaries use.

## Main results

* `isIso_sigmaDesc_irreducibleComponentι`: a reduced Noetherian scheme whose local rings are domains is the disjoint union of its irreducible components.
* `exists_compactification_of_isRegularScheme`: Nagata's compactification theorem for a regular scheme.
* `isReduced_image`: the scheme-theoretic image of a quasi-compact morphism from a reduced scheme is reduced.
* `ResolutionConclusionsOver.regularCompactification`, `regularCompactification_of_statements`, `regularCompactification_of_statements_charP`: Corollary 25.1.1.
* `smoothCompactification_of_statements`, `smoothCompactification_of_statements_charP`: Corollary 25.1.2(b).
* `ResolutionConclusionsOver.regularProjectiveModel`, `smoothProjectiveModel_of_statements`, `smoothProjectiveModel_of_statements_charP`: Corollary 25.1.2(a).
* `ResolutionConclusionsOver.regularProperModel`, `smoothProperModel_of_statements`, `smoothProperModel_of_statements_charP`: Corollary 25.1.2(a) with a proper model, by Corollary 25.1.1.

## The choices

The open immersion `U ⊆ W` of the book is an open immersion `j : U ⟶ W` over `k`, and the snc divisor `W ∖ U` is an ideal sheaf on `W` with support the complement of the range of `j`. As in `resolution_of_statements`, the inputs of Theorem 12.3.1 are a named hypothesis. Over a field of characteristic `p` they are proved (`OneBlowup.OneBlowupInputs.of_charP`), and each corollary has a form with the suffix `_charP` that takes no `hin`.

Corollary 25.1.2(a) asks for a projective model of a function field. Mathlib has no projective morphisms, and a projective model is a scheme `Proj` over `k` of a graded `k`-algebra generated in degree `1` by finitely many elements (`IsProjOver`). As in the book, the proof takes the closure of an affine model in a projective space (`exists_isProjOver_isOpenImmersion`) and the strong resolution of conclusion (2) of Theorem 22.1.1, a blowup, which is `Proj` over `k` (`IsUniversalBlowup.isProjOver_comp`). The earlier form with a proper model (`smoothProperModel_of_statements`) compactifies the regular locus of an affine model by Corollary 25.1.1 instead.

## References

* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007) 205-257, Theorem 4.1.
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace Singularity

/-- Appendix A.2.7, Nagata's compactification theorem [Con07, Theorem 4.1], over a field: every separated scheme of finite type over a field `k` is an open subscheme of a scheme proper over `k`. The book states it over a quasi-compact quasi-separated base. Its proof uses only this case, and only for a regular scheme, which `exists_compactification_of_isRegularScheme` proves. The general case, for a scheme that is not reduced or not a disjoint union of integral schemes, is not proved here. -/
def NagataCompactification : Prop :=
  ∀ (k : Type u) [Field k] (U : Scheme.{u}) (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f], ∃ (Y : Scheme.{u}) (ι : U ⟶ Y) (g : Y ⟶ Spec (.of k)),
      IsOpenImmersion ι ∧ IsProper g ∧ ι ≫ g = f

/-- The scheme-theoretic image of a quasi-compact morphism `f : X ⟶ Y` from a reduced scheme is reduced. On an affine open `V` of `Y`, its ring is `Γ(Y, V)` modulo the kernel of `Γ(Y, V) → Γ(X, f⁻¹ V)`, a subring of the reduced ring `Γ(X, f⁻¹ V)`. -/
instance isReduced_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    IsReduced f.image := by
  have (V : Y.affineOpens) : IsReduced (f.ker.subschemeCover.openCover.X V) := by
    have : _root_.IsReduced (Γ(Y, V) ⧸ f.ker.ideal V) := by
      rw [Scheme.Hom.ker_apply]
      exact isReduced_of_injective _ (RingHom.kerLift_injective _)
    exact (inferInstance : IsReduced (Spec (.of (Γ(Y, V) ⧸ f.ker.ideal V))))
  exact @IsReduced.of_openCover f.image f.ker.subschemeCover.openCover this

open CategoryTheory.Limits in
/-- A reduced Noetherian scheme `X` whose local rings are domains is the disjoint union of its irreducible components, with the reduced structure. A point with a domain stalk lies on one component only (`Components.eq_of_mem_of_isDomain`), so the open sets off the other components cover `X`, and over each of them the inclusion of its component is an isomorphism (`Reduction.isIso_sigmaDesc_restrict_iSup`). -/
theorem isIso_sigmaDesc_irreducibleComponentι {X : Scheme.{u}} [IsNoetherian X] [IsReduced X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    IsIso (Sigma.desc fun Z : irreducibleComponents X => X.irreducibleComponentι Z.1 Z.2) := by
  let σ := (irreducibleComponents X : Set (Set X))
  let j : ∀ Z : σ, X.irreducibleComponent Z.1 Z.2 ⟶ X := fun Z => X.irreducibleComponentι Z.1 Z.2
  let W : σ → X.Opens := fun Z => X.irreducibleComponentOpen Z.1
  have hW : ⨆ _ : Unit, ⨆ Z, W Z = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have := hX x
    obtain ⟨Z0, hZ0, hxZ0⟩ := Components.exists_mem_irreducibleComponents x
    have hx : x ∈ W ⟨Z0, hZ0⟩ := Components.mem_irreducibleComponentOpen X Z0 fun Z' hZ' hx' =>
      Components.eq_of_mem_of_isDomain hZ' hZ0 hx' hxZ0
    simp only [iSup_const]
    exact (le_iSup W ⟨Z0, hZ0⟩) hx
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hW
    fun _ => ?_
  refine Reduction.isIso_sigmaDesc_restrict_iSup j W
    (fun Z => Components.isIso_irreducibleComponentι_restrict X Z.1 Z.2 (W Z) le_rfl)
    fun Z Z' x' hx => ?_
  by_contra hne
  refine hx ⟨Z'.1, ⟨Z'.2, fun h => hne (Subtype.ext h)⟩, ?_⟩
  have : j Z' x' ∈ Set.range (j Z') := ⟨x', rfl⟩
  rwa [Components.range_irreducibleComponentι] at this

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.Limits in
/-- **Nagata's compactification theorem for a regular scheme**, Appendix A.2.7 of the book for a regular `U`, the case that Corollaries 25.1.1 and 25.1.2 use. A regular scheme `U`, separated, quasi-compact and locally of finite type over `k`, is an open subscheme of a scheme proper over `k`.

The local rings of `U` are domains, so `U` is the finite disjoint union of its irreducible components `U_i` (`isIso_sigmaDesc_irreducibleComponentι`), and each `U_i` is integral. Nagata's theorem for an integral scheme (`NagataScheme.exists_compactification_of_isIntegral`) gives open immersions `U_i ⟶ Y_i` with `Y_i` proper over `k`. The disjoint union of the `Y_i` is proper over `k` (`Reduction.isProper_sigmaDesc`), and the disjoint union of the open immersions is an open immersion, since their images lie in the disjoint pieces `Y_i`. -/
theorem exists_compactification_of_isRegularScheme {k : Type u} [Field k] (U : Scheme.{u})
    (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hU : IsRegularScheme U) :
    ∃ (Y : Scheme.{u}) (ι : U ⟶ Y) (g : Y ⟶ Spec (.of k)),
      IsOpenImmersion ι ∧ IsProper g ∧ ι ≫ g = f := by
  have : IsReduced U := isReduced_of_isRegularScheme hU
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian U := {}
  let σ := (irreducibleComponents U : Set (Set U))
  have : Finite σ := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  let j : ∀ Z : σ, U.irreducibleComponent Z.1 Z.2 ⟶ U := fun Z => U.irreducibleComponentι Z.1 Z.2
  have : IsIso (Sigma.desc j) := isIso_sigmaDesc_irreducibleComponentι fun x => by
    have : IsRegularLocalRing (U.presheaf.stalk x) := hU x
    exact Algebra.isDomain_of_isRegularLocalRing _
  choose Y ι g hι hg hιg using fun Z : σ =>
    NagataScheme.exists_compactification_of_isIntegral (U.irreducibleComponent Z.1 Z.2) (j Z ≫ f)
  have : ∀ Z, IsOpenImmersion (ι Z ≫ Sigma.ι Y Z) := fun Z => by have := hι Z; infer_instance
  have : ∀ Z, IsProper (g Z) := hg
  let ι' := Sigma.desc fun Z => ι Z ≫ Sigma.ι Y Z
  have : IsOpenImmersion ι' := by
    refine isOpenImmersion_sigmaDesc _ _ fun Z Z' hne => ?_
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    refine hne (Reduction.eq_of_sigmaι_eq (ι Z' b) (ι Z a) ?_).symm
    simpa only [Scheme.Hom.comp_apply] using hb
  have : LocallyOfFiniteType (Sigma.desc g) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFiniteType) fun Z => inferInstance
  have : IsLocallyNoetherian (∐ Y) := LocallyOfFiniteType.isLocallyNoetherian (Sigma.desc g)
  refine ⟨∐ Y, inv (Sigma.desc j) ≫ ι', Sigma.desc g, inferInstance,
    Reduction.isProper_sigmaDesc g, ?_⟩
  rw [Category.assoc, IsIso.inv_comp_eq]
  refine Sigma.hom_ext _ _ fun Z => ?_
  simp [ι', hιg]

/-- Corollary 25.1.1 from the conclusions of Theorem 22.1.1 over `k`. Let `U` be a regular separated scheme of finite type over `k` with `dim U ≤ n`. Then there is an open immersion `j : U ⟶ W` over `k` into a regular scheme `W` proper over `k` such that `U` is dense in `W` and `W ∖ U` is an snc divisor of `W`. If `k` is perfect, `W` is smooth over `k`.

Step 1: Nagata's theorem for a regular scheme (`exists_compactification_of_isRegularScheme`) gives `ι : U ⟶ Ū`, and `Z` is its scheme-theoretic image, the reduced closure of `U`, with `U` dense and open in `Z`. Step 2: the complement `E` of `U` is closed and nowhere dense and contains `Sing Z`. Step 3: conclusion (1) gives a strong resolution `σ : W ⟶ Z` of `(Z, E)`, an isomorphism over `U` (Proposition 8.1.4(1)) with `σ⁻¹(U)` dense (Proposition 8.1.4(2)). Step 4: `W` is proper over `k`, and smooth if `k` is perfect [RegSm]. -/
theorem ResolutionConclusionsOver.regularCompactification {n : ℕ} {k : Type u} [Field k]
    (h : ResolutionConclusionsOver n k) (U : Scheme.{u})
    (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hU : IsRegularScheme U) (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ IsRegularScheme W ∧ Dense (Set.range j) ∧
        (∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D) ∧
          (PerfectField k → Smooth g) := by
  obtain ⟨Y, ι, g, _, _, hιg⟩ := exists_compactification_of_isRegularScheme U f hU
  have : QuasiCompact (ι ≫ g) := hιg ▸ inferInstance
  have : QuasiCompact ι := QuasiCompact.of_comp ι g
  have : IsReduced U := isReduced_of_isRegularScheme hU
  -- Step 1: the reduced closure `Z` of `U` in `Ū`, with the dense open immersion `e : U ⟶ Z`.
  let e := ι.toImage
  let hZ : ι.image ⟶ Spec (.of k) := ι.imageι ≫ g
  have : IsVariety ι.image hZ := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := Reduction.isNoetherian_of_isVariety hZ
  have hopen : IsOpen (Set.range e) := e.isOpenEmbedding.isOpen_range
  have hdimZ : topologicalKrullDim ι.image ≤ n := by
    refine (topologicalKrullDim_le_of_dense hZ hopen e.denseRange).trans ?_
    rwa [← IsHomeomorph.topologicalKrullDim_eq _
      e.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph]
  -- Step 2: the pair `(Z, E)` with `E = Z ∖ U`.
  let E : Closeds ι.image := ⟨(Set.range e)ᶜ, hopen.isClosed_compl⟩
  have hB : ((Scheme.IdealSheafData.vanishingIdeal E).support : Set ι.image) = (Set.range e)ᶜ := by
    simp [E]
  have hsing : (regularLocus ι.image)ᶜ ⊆ (Set.range e)ᶜ := by
    refine Set.compl_subset_compl.2 ?_
    rintro _ ⟨x, rfl⟩
    have := hU x
    have : IsIso (e.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 x
    exact IsRegularLocalRing.of_ringEquiv (asIso (e.stalkMap x)).commRingCatIsoToRingEquiv.symm
  have hint : interior ((Scheme.IdealSheafData.vanishingIdeal E).support : Set ι.image) = ∅ := by
    rw [hB, interior_eq_empty_iff_dense_compl, compl_compl]
    exact e.denseRange
  -- Step 3: the strong resolution `σ : W ⟶ Z` of the pair, an isomorphism over `U`.
  obtain ⟨W, σ, J, hJ⟩ := h.oneBlowup ι.image hZ hdimZ _ (hB ▸ hsing) hint
  obtain ⟨V, hV, _⟩ := hJ.exists_isIso_compl
  have hVe : Set.range e = Set.range V.ι := by rw [Scheme.Opens.range_ι, hV, hB, compl_compl]
  let a : U ⟶ σ ⁻¹ᵁ V := (IsOpenImmersion.isoOfRangeEq e V.ι hVe).hom ≫ inv (σ ∣_ V)
  let j : U ⟶ W := a ≫ (σ ⁻¹ᵁ V).ι
  have hjσ : j ≫ σ = e := by
    simp only [j, a, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  have hrange : Set.range j = σ ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal E).support : Set _)ᶜ := by
    have hj : ⇑j = ⇑(σ ⁻¹ᵁ V).ι ∘ ⇑a := rfl
    rw [hj, a.surjective.range_comp, Scheme.Opens.range_ι, ← hV]
    rfl
  -- Step 4: properness and smoothness.
  have := hJ.proper
  obtain ⟨D, hD, hsnc⟩ := hJ.snc
  refine ⟨W, σ ≫ hZ, j, inferInstance, ?_, inferInstance, hJ.regular, ?_, ⟨D, ?_, hsnc⟩,
    fun _ => smooth_of_regularLocus_eq_univ W _ ((regularLocus_eq_univ_iff W).2 hJ.regular)⟩
  · rw [← Category.assoc, hjσ, Scheme.Hom.toImage_imageι_assoc, hιg]
  · rw [hrange]
    exact hJ.dense_preimage_compl hint
  · rw [hD, hrange, Set.preimage_compl, compl_compl]

/-- Corollary 25.1.1, regular compactification. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Let `U` be a regular separated scheme of finite type over `k` with `dim U ≤ n`. Then there is an open immersion `U ⊆ W` into a regular scheme `W` proper over `k` such that `U` is dense in `W` and `W ∖ U` is an snc divisor of `W`. If `k` is perfect, `W` is smooth over `k`.

The open immersion is `j : U ⟶ W` over `k`, and the divisor is an ideal sheaf on `W` with support the complement of the range of `j`. Nagata's compactification theorem, Appendix A.2.7, is proved for a regular `U` (`exists_compactification_of_isRegularScheme`). As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis. -/
theorem regularCompactification_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (h : MainInputsOver p n k)
    (hin : OneBlowup.OneBlowupInputs.{u} p)
    (U : Scheme.{u}) (f : U ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (hU : IsRegularScheme U)
    (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ IsRegularScheme W ∧ Dense (Set.range j) ∧
        (∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D) ∧
          (PerfectField k → Smooth g) :=
  (resolution_of_statements k hk h hin).regularCompactification U f hU hdim

/-- Corollary 25.1.1 in characteristic `p`: `regularCompactification_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem regularCompactification_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : MainInputsOver p n k)
    (U : Scheme.{u}) (f : U ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (hU : IsRegularScheme U)
    (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ IsRegularScheme W ∧ Dense (Set.range j) ∧
        (∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D) ∧
          (PerfectField k → Smooth g) :=
  regularCompactification_of_statements k hk h (.of_charP p) U f hU hdim

/-- Corollary 25.1.2(b), smooth compactification over perfect fields. Let `k` be a perfect field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Then every smooth separated scheme `U` of finite type over `k` with `dim U ≤ n` is a dense open subscheme of a smooth proper scheme `W` over `k` such that `W ∖ U` is an snc divisor.

A smooth scheme over a field is regular (`regularLocus_eq_univ_of_smooth`), so Corollary 25.1.1 applies. The hypotheses are those of `regularCompactification_of_statements`. -/
theorem smoothCompactification_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (h : MainInputsOver p n k)
    (hin : OneBlowup.OneBlowupInputs.{u} p)
    (U : Scheme.{u}) (f : U ⟶ Spec (.of k)) [Smooth f]
    [QuasiCompact f] [IsSeparated f] (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ Smooth g ∧ Dense (Set.range j) ∧
        ∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D := by
  obtain ⟨W, g, j, hj, hjg, hg, -, hd, hD, hsm⟩ := regularCompactification_of_statements k
    (isFFiniteField_of_perfectRing k p) h hin U f ((regularLocus_eq_univ_iff U).1 (regularLocus_eq_univ_of_smooth U f)) hdim
  exact ⟨W, g, j, hj, hjg, hg, hsm ‹_›, hd, hD⟩

/-- Corollary 25.1.2(b) in characteristic `p`: `smoothCompactification_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem smoothCompactification_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [PerfectField k] [CharP k p] (h : MainInputsOver p n k)
    (U : Scheme.{u}) (f : U ⟶ Spec (.of k)) [Smooth f]
    [QuasiCompact f] [IsSeparated f] (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ Smooth g ∧ Dense (Set.range j) ∧
        ∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D :=
  smoothCompactification_of_statements k h (.of_charP p) U f hdim

/-- A function field `K/k` has an affine model: if `K = k(a_1, ..., a_m)`, then `k[a_1, ..., a_m]` is finitely generated over `k` with fraction field `K`. -/
theorem IsFunctionField.exists_isAffineModel {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) : ∃ A : Subalgebra k K, IsAffineModel A := by
  obtain ⟨s, hs⟩ := hK
  refine ⟨Algebra.adjoin k s, Subalgebra.fg_adjoin_finset s, IsFractionRing.of_field _ K fun z => ?_⟩
  have hz : z ∈ IntermediateField.adjoin k (s : Set K) := hs ▸ IntermediateField.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩

section FunctionField

variable {k : Type u} [Field k]

/-- Let `j : X ⟶ Y` be an open immersion of integral schemes over `k`. Then `j` identifies the function fields: `K(Y) ≅ K(X)` as `k`-algebras. The open immersion maps the generic point of `X` to the generic point of `Y`, and its map on that stalk is an isomorphism. -/
theorem nonempty_functionField_algEquiv {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Y) [IsOpenImmersion j] (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (h : j ≫ g = f) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra g
    Nonempty (Y.functionField ≃ₐ[k] X.functionField) := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  have hY : Inseparable (genericPoint Y) (j (genericPoint X)) :=
    .of_eq (genericPoint_eq_of_isOpenImmersion j).symm
  let e : Y.functionField ≅ X.functionField :=
    Y.presheaf.stalkCongr hY ≪≫ asIso (j.stalkMap (genericPoint X))
  refine ⟨AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) fun a => ?_⟩
  subst h
  have key : Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ e.hom =
      j.app ⊤ ≫ X.presheaf.germ (j ⁻¹ᵁ ⊤) (genericPoint X) trivial :=
    (Y.presheaf.germ_stalkSpecializes_assoc (U := ⊤) (y := genericPoint Y) trivial hY.ge
      _).trans (j.germ_stalkMap ⊤ (genericPoint X) trivial)
  exact congr(($key).hom (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom a))

/-- Let `A ⊆ K` be a `k`-subalgebra with fraction field `K`. Then the function field of `Spec A`, a `k`-algebra through `Spec A ⟶ Spec k`, is `K`. -/
theorem nonempty_functionField_Spec_algEquiv {K : Type u} [Field K] [Algebra k K]
    (A : Subalgebra k K) [IsFractionRing A K] :
    letI := functionFieldAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    Nonempty ((Spec (.of A)).functionField ≃ₐ[k] K) := by
  let _ := functionFieldAlgebra (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  have : IsDomain (CommRingCat.of A) := inferInstanceAs (IsDomain A)
  let _ : Algebra A (Spec (.of A)).functionField := instAlgebraCarrierFunctionFieldSpec (.of A)
  have : IsFractionRing A (Spec (.of A)).functionField :=
    functionField_isFractionRing_of_affine (.of A)
  have : IsScalarTower k A (Spec (.of A)).functionField := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    have h₁ : algebraMap k (Spec (.of A)).functionField a =
        (Spec (.of A)).presheaf.germ ⊤ _ trivial (((Scheme.ΓSpecIso (.of k)).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop) a) := rfl
    have h₂ : ∀ b : A, algebraMap A (Spec (.of A)).functionField b =
        (Spec (.of A)).presheaf.germ ⊤ _ trivial ((Scheme.ΓSpecIso (.of A)).inv b) := fun _ => rfl
    rw [h₁, h₂, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  exact ⟨(IsLocalization.algEquiv (nonZeroDivisors A) (Spec (.of A)).functionField
    K).restrictScalars k⟩

end FunctionField

/-- Corollary 25.1.2(a) from the conclusions of Theorem 22.1.1 over `k`, in a form over any field. Let `K/k` be a function field with `trdeg_k K ≤ n`. Then there is an integral regular scheme `W` proper over `k` with function field `K`, and `W` is smooth over `k` if `k` is perfect.

The book takes an affine model `X_0 = Spec A` of `K`, its closure `X` in a projective space, and a strong resolution of `X`. Here the regular locus `U` of `Spec A` is a regular open subscheme with function field `K`, of dimension at most `trdeg_k K`, and Corollary 25.1.1 (`regularCompactification`) gives a dense open immersion `U ⟶ W` with `W` regular and proper over `k`. The scheme `W` is regular, so reduced, and irreducible as the closure of the image of `U`, so it is integral, and the open immersions `U ⟶ W` and `U ⟶ Spec A` identify the function fields of `W`, `U` and `Spec A` with `K`. -/
theorem ResolutionConclusionsOver.regularProperModel {n : ℕ} {k : Type u} [Field k]
    (h : ResolutionConclusionsOver n k) {K : Type u} [Field K]
    [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : IsIntegral W), IsProper g ∧
      IsRegularScheme W ∧ (PerfectField k → Smooth g) ∧
        letI := functionFieldAlgebra g
        Nonempty (W.functionField ≃ₐ[k] K) := by
  obtain ⟨A, hfg, hfr⟩ := hK.exists_isAffineModel
  have hft : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  let f : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : IsVariety (Spec (.of A)) f :=
    ⟨inferInstance, HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hft),
      inferInstance, inferInstance⟩
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have := Reduction.isNoetherian_of_isVariety f
  have hX : topologicalKrullDim (Spec (.of A)) ≤ n := by
    rw [show topologicalKrullDim (Spec (.of A)) = ringKrullDim A from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A, ringKrullDim_eq_toENat_trdeg k A,
      ← trdeg_eq_of_isFractionRing k A K]
    exact WithBot.coe_le_coe.mpr (Cardinal.toENat_le_natCast.mpr htr)
  -- The regular locus `U` of `Spec A`, a nonempty regular open subscheme.
  let U : (Spec (.of A)).Opens := ⟨regularLocus _, regularLocus_isOpen_of_field _ f⟩
  have : Nonempty U := by
    have hd := interior_compl_regularLocus_of_isReduced (Spec (.of A))
    rw [interior_eq_empty_iff_dense_compl, compl_compl] at hd
    obtain ⟨x, hx⟩ := hd.nonempty
    exact ⟨⟨x, hx⟩⟩
  have hU : IsRegularScheme U := fun x => by
    have : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk (U.ι x)) := x.2
    exact IsRegularLocalRing.of_ringEquiv (asIso (U.ι.stalkMap x)).commRingCatIsoToRingEquiv
  have hdimU : topologicalKrullDim U ≤ n :=
    U.ι.isEmbedding.isInducing.topologicalKrullDim_le.trans hX
  -- Corollary 25.1.1 for `U`.
  obtain ⟨W, g, j, _, hjg, hg, hW, hd, -, hsm⟩ := h.regularCompactification U (U.ι ≫ f) hU hdimU
  have : IsIntegral W := by
    have := isReduced_of_isRegularScheme hW
    have : IrreducibleSpace W := by
      rw [irreducibleSpace_def, Set.top_eq_univ, ← hd.closure_eq, ← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ U).image j j.continuous.continuousOn).closure
    exact isIntegral_of_irreducibleSpace_of_isReduced W
  -- The function fields of `W`, `U` and `Spec A`.
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  let _ := functionFieldAlgebra (U.ι ≫ f)
  obtain ⟨e₁⟩ := nonempty_functionField_algEquiv j (U.ι ≫ f) g hjg
  obtain ⟨e₂⟩ := nonempty_functionField_algEquiv U.ι (U.ι ≫ f) f rfl
  obtain ⟨e₃⟩ := nonempty_functionField_Spec_algEquiv A
  exact ⟨W, g, inferInstance, hg, hW, hsm, ⟨e₁.trans (e₂.symm.trans e₃)⟩⟩

/-- Corollary 25.1.2(a), smooth models of function fields over perfect fields. Let `k` be a perfect field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Then every function field `K/k` with `trdeg_k K ≤ n` has a smooth proper model: an integral scheme `W`, smooth and proper over `k`, with function field `K`.

The book asks for a projective model. Mathlib has no projective morphisms, so `W` is proper over `k`, as in `Statements/Fundamental.lean`; the proof of the book gives a projective model from the closure of an affine model in a projective space, and this proof uses Nagata's theorem for a regular scheme (`exists_compactification_of_isRegularScheme`, Appendix A.2.7) in its place. The function field `K(W)` is a `k`-algebra through `g` (`functionFieldAlgebra`). As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis, and `k` is F-finite since it is perfect (`isFFiniteField_of_perfectRing`). -/
theorem smoothProperModel_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (h : MainInputsOver p n k)
    (hin : OneBlowup.OneBlowupInputs.{u} p)
    {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : IsIntegral W), Smooth g ∧ IsProper g ∧
      letI := functionFieldAlgebra g
      Nonempty (W.functionField ≃ₐ[k] K) := by
  obtain ⟨W, g, hi, hg, -, hsm, he⟩ :=
    (resolution_of_statements k (isFFiniteField_of_perfectRing k p) h hin).regularProperModel
      hK htr
  exact ⟨W, g, hi, hsm ‹_›, hg, he⟩

/-- Corollary 25.1.2(a) with a proper model, in characteristic `p`: `smoothProperModel_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem smoothProperModel_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (h : MainInputsOver p n k)
    {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : IsIntegral W), Smooth g ∧ IsProper g ∧
      letI := functionFieldAlgebra g
      Nonempty (W.functionField ≃ₐ[k] K) :=
  smoothProperModel_of_statements k h (.of_charP p) hK htr

/-- Corollary 25.1.2(a) from the conclusions of Theorem 22.1.1 over `k`, in a form over any field. Let `K/k` be a function field with `trdeg_k K ≤ n`. Then there is an integral regular scheme `W`, `Proj` over `k` (`IsProjOver`), with function field `K`, and `W` is smooth over `k` if `k` is perfect.

This is the proof of the book. Let `A` be an affine model of `K` and `X` the closure of `Spec A` in a projective space (`exists_isProjOver_isOpenImmersion`). It is integral and `Proj` over `k`, and contains `Spec A` as a dense open subscheme, so `dim X ≤ trdeg_k K` (`topologicalKrullDim_le_of_dense`). Conclusion (2) gives a strong resolution `σ : W = Bl_J X ⟶ X` of `X`, an isomorphism over the regular locus `U` of `X`, with `σ⁻¹(U)` dense. The blowup of a scheme `Proj` over `k` along an ideal of finite type is `Proj` over `k` (`IsUniversalBlowup.isProjOver_comp`). The scheme `W` is regular, so reduced, and irreducible as the closure of `σ⁻¹(U) ≅ U`, so it is integral. The open immersions `σ⁻¹(U) ⟶ W`, `σ⁻¹(U) ≅ U ⟶ X` and `Spec A ⟶ X` identify the function fields of `W`, `X` and `Spec A` with `K`. -/
theorem ResolutionConclusionsOver.regularProjectiveModel {n : ℕ} {k : Type u} [Field k]
    (h : ResolutionConclusionsOver n k) {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : IsIntegral W), IsProjOver g ∧
      IsRegularScheme W ∧ (PerfectField k → Smooth g) ∧
        letI := functionFieldAlgebra g
        Nonempty (W.functionField ≃ₐ[k] K) := by
  obtain ⟨A, hfg, hfr⟩ := hK.exists_isAffineModel
  have hft : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  have hA : topologicalKrullDim (Spec (.of A)) ≤ n := by
    rw [show topologicalKrullDim (Spec (.of A)) = ringKrullDim A from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A, ringKrullDim_eq_toENat_trdeg k A,
      ← trdeg_eq_of_isFractionRing k A K]
    exact WithBot.coe_le_coe.mpr (Cardinal.toENat_le_natCast.mpr htr)
  -- The closure `X` of `Spec A` in a projective space.
  obtain ⟨X, gX, j, hp, _, _, hd, hjg⟩ := exists_isProjOver_isOpenImmersion k A
  have := hp.isProper
  have : IsVariety X gX := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have := Reduction.isNoetherian_of_isVariety gX
  have hdim : topologicalKrullDim X ≤ n := by
    refine (topologicalKrullDim_le_of_dense gX j.isOpenEmbedding.isOpen_range hd).trans ?_
    rwa [← IsHomeomorph.topologicalKrullDim_eq _
      j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph]
  -- The strong resolution `σ : W ⟶ X`, `Proj` over `k`.
  obtain ⟨W, σ, J, -, hJ, hres⟩ := h.resolution X gX hdim
  have hWp : IsProjOver (σ ≫ gX) :=
    hJ.isBlowup.isUniversalBlowup.isProjOver_comp hp (isFiniteTypeIdeal_of_isLocallyNoetherian J)
  have := hJ.proper
  -- `W` is integral: the closure of `σ⁻¹(U) ≅ U`, with `U` the regular locus of `X`.
  obtain ⟨U, hU, _⟩ := hres.isIso_over
  have : Nonempty U := by
    have hr := interior_compl_regularLocus_of_isReduced X
    rw [interior_eq_empty_iff_dense_compl, compl_compl, ← hU] at hr
    obtain ⟨x, hx⟩ := hr.nonempty
    exact ⟨⟨x, hx⟩⟩
  have : Nonempty (σ ⁻¹ᵁ U) := by
    obtain ⟨x⟩ := ‹Nonempty U›
    exact ⟨inv (σ ∣_ U) x⟩
  have : IsIntegral (σ ⁻¹ᵁ U) := isIntegral_of_isOpenImmersion (σ ∣_ U ≫ U.ι)
  have : IsIntegral W := by
    have := isReduced_of_isRegularScheme hJ.regular
    have hr : Set.range (σ ⁻¹ᵁ U).ι = σ.base ⁻¹' regularLocus X := by
      rw [Scheme.Opens.range_ι, ← hU]
      rfl
    have hdW : Dense (Set.range (σ ⁻¹ᵁ U).ι) := by
      rw [hr]
      exact hres.dense
    have : IrreducibleSpace W := by
      rw [irreducibleSpace_def, Set.top_eq_univ, ← hdW.closure_eq, ← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ (σ ⁻¹ᵁ U)).image _
        (σ ⁻¹ᵁ U).ι.continuous.continuousOn).closure
    exact isIntegral_of_irreducibleSpace_of_isReduced W
  -- The function fields of `W`, `X` and `Spec A`.
  let f : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra gX
  let _ := functionFieldAlgebra (σ ≫ gX)
  let _ := functionFieldAlgebra ((σ ⁻¹ᵁ U).ι ≫ σ ≫ gX)
  obtain ⟨e₁⟩ := nonempty_functionField_algEquiv (σ ⁻¹ᵁ U).ι _ (σ ≫ gX) rfl
  obtain ⟨e₂⟩ := nonempty_functionField_algEquiv (σ ∣_ U ≫ U.ι) ((σ ⁻¹ᵁ U).ι ≫ σ ≫ gX) gX
    (by rw [Category.assoc, morphismRestrict_ι_assoc])
  obtain ⟨e₃⟩ := nonempty_functionField_algEquiv j f gX hjg
  obtain ⟨e₄⟩ := nonempty_functionField_Spec_algEquiv A
  exact ⟨W, σ ≫ gX, inferInstance, hWp, hJ.regular,
    fun _ => smooth_of_regularLocus_eq_univ W _ ((regularLocus_eq_univ_iff W).2 hJ.regular),
    ⟨e₁.trans (e₂.symm.trans (e₃.trans e₄))⟩⟩

/-- Corollary 25.1.2(a), smooth projective models of function fields over perfect fields. Let `k` be a perfect field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Then every function field `K/k` with `trdeg_k K ≤ n` has a smooth projective model: an integral scheme `W`, smooth and projective over `k`, with function field `K`.

Projective over `k` is `IsProjOver`: `W` is `Proj` of a graded `k`-algebra generated in degree `1` by finitely many elements, a closed subscheme of a projective space over `k`. The function field `K(W)` is a `k`-algebra through `g` (`functionFieldAlgebra`). As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis, and `k` is F-finite since it is perfect (`isFFiniteField_of_perfectRing`). The proof takes a closure in a projective space, so it uses no compactification theorem. -/
theorem smoothProjectiveModel_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (h : MainInputsOver p n k)
    (hin : OneBlowup.OneBlowupInputs.{u} p) {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : IsIntegral W), Smooth g ∧ IsProjOver g ∧
      letI := functionFieldAlgebra g
      Nonempty (W.functionField ≃ₐ[k] K) := by
  obtain ⟨W, g, hi, hg, -, hsm, he⟩ :=
    (resolution_of_statements k (isFFiniteField_of_perfectRing k p) h hin).regularProjectiveModel
      hK htr
  exact ⟨W, g, hi, hsm ‹_›, hg, he⟩

/-- Corollary 25.1.2(a) in characteristic `p`: `smoothProjectiveModel_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem smoothProjectiveModel_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [PerfectField k] [CharP k p] (h : MainInputsOver p n k)
    {K : Type u} [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : IsIntegral W), Smooth g ∧ IsProjOver g ∧
      letI := functionFieldAlgebra g
      Nonempty (W.functionField ≃ₐ[k] K) :=
  smoothProjectiveModel_of_statements k h (.of_charP p) hK htr

end Singularity
