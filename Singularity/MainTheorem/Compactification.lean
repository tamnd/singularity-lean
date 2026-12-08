/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.Corollaries
import Singularity.Scheme.Components
import Singularity.Scheme.Dimension
import Singularity.Scheme.SmoothRegular

/-!
# A regular compactification

This file proves Corollary 25.1.1 of Volume 10, the regular compactification, and Corollary 25.1.2(b), the smooth compactification over perfect fields, under the hypotheses of Theorem 22.1.1. Nagata's compactification theorem [Con07, Theorem 4.1], Appendix A.2.7 of the book, is a cited input.

Let `U` be a regular separated scheme of finite type over `k`. Nagata's theorem gives an open immersion `ι : U ⟶ Ū` with `Ū` proper over `k`. The scheme-theoretic image `Z` of `ι` is the closure of `U` with its reduced structure, and `U` is a dense open subscheme of `Z` (`Scheme.Hom.toImage`). So `Z` is a variety, proper over `k`, of the dimension of `U` (`topologicalKrullDim_le_of_dense`), and the complement `E` of `U` is closed, nowhere dense and contains the singular locus of `Z`. Conclusion (1) of Theorem 22.1.1 gives a strong resolution `σ : W ⟶ Z` of the pair `(Z, E)`. It is an isomorphism over `U`, the preimage of `U` is dense, and the preimage of `E` is an snc divisor.

## Main definitions

* `NagataCompactification`: Nagata's compactification theorem over a field, Appendix A.2.7.

## Main results

* `isReduced_image`: the scheme-theoretic image of a quasi-compact morphism from a reduced scheme is reduced.
* `topologicalKrullDim_le_of_dense`: a reduced Noetherian scheme locally of finite type over a field has the dimension of each dense open subset.
* `ResolutionConclusionsOver.regularCompactification`, `regularCompactification_of_statements`: Corollary 25.1.1.
* `smoothCompactification_of_statements`: Corollary 25.1.2(b).

## The choices

The open immersion `U ⊆ W` of the book is an open immersion `j : U ⟶ W` over `k`, and the snc divisor `W ∖ U` is an ideal sheaf on `W` with support the complement of the range of `j`. As in `resolution_of_statements`, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` are a named hypothesis, and `k` may be any field.

## References

* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007) 205-257, Theorem 4.1.
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace Singularity

/-- Appendix A.2.7, Nagata's compactification theorem [Con07, Theorem 4.1], over a field: every separated scheme of finite type over a field `k` is an open subscheme of a scheme proper over `k`. The book states it over a quasi-compact quasi-separated base. Its proof uses only this case. -/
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

/-- Let `e` be an inducing map and `S` an irreducible set in the range of `e`. Then the preimage of `S` is irreducible. -/
theorem isIrreducible_preimage_of_subset_range {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {e : α → β} (he : Topology.IsInducing e) {S : Set β} (hS : IsIrreducible S)
    (hSe : S ⊆ Set.range e) : IsIrreducible (e ⁻¹' S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, hx⟩ := hS.nonempty
    obtain ⟨a, rfl⟩ := hSe hx
    exact ⟨a, hx⟩
  · rintro u v hu hv ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
    obtain ⟨u', hu', rfl⟩ := he.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := he.isOpen_iff.1 hv
    obtain ⟨_, hzS, hzu, hzv⟩ := hS.2 u' v' hu' hv' ⟨_, haS, hau⟩ ⟨_, hbS, hbv⟩
    obtain ⟨c, rfl⟩ := hSe hzS
    exact ⟨c, hzS, hzu, hzv⟩

/-- Let `Z` be a reduced Noetherian scheme locally of finite type over a field `k`, and let `O` be a dense open subset of `Z`. Then `dim Z ≤ dim O`. A chain of irreducible closed subsets of `Z` lies in an irreducible component `C`. With its reduced structure `C` is integral, so it has the dimension of its nonempty open subset `C ∩ O`, which is at most the dimension of `O`. -/
theorem topologicalKrullDim_le_of_dense {k : Type u} [Field k] {Z : Scheme.{u}} [IsNoetherian Z]
    [IsReduced Z] (h : Z ⟶ Spec (.of k)) [LocallyOfFiniteType h] {O : Set Z} (hO : IsOpen O)
    (hd : Dense O) : topologicalKrullDim Z ≤ topologicalKrullDim O := by
  show krullDim (IrreducibleCloseds Z) ≤ _
  refine iSup_le fun s => ?_
  obtain ⟨C, hC, hsC⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ s.last.isIrreducible
  let ι := Z.irreducibleComponentι C hC
  have hι : Set.range ι = C := Components.range_irreducibleComponentι Z C hC
  have hsub (i : Fin (s.length + 1)) : (s i : Set Z) ⊆ Set.range ι := by
    rw [hι]
    exact (SetLike.coe_subset_coe.2 (s.monotone (Fin.le_last i))).trans hsC
  let T (i : Fin (s.length + 1)) : IrreducibleCloseds (Z.irreducibleComponent C hC) :=
    ⟨ι ⁻¹' s i,
      isIrreducible_preimage_of_subset_range ι.isEmbedding.isInducing (s i).isIrreducible (hsub i),
      (s i).isClosed.preimage ι.continuous⟩
  have hT (i : Fin s.length) : T (Fin.castSucc i) < T i.succ := by
    have hlt : s (Fin.castSucc i) < s i.succ := s.step i
    have hle : ι ⁻¹' s (Fin.castSucc i) ⊆ ι ⁻¹' s i.succ :=
      Set.preimage_mono (SetLike.coe_subset_coe.2 hlt.le)
    refine lt_of_le_of_ne (show T (Fin.castSucc i) ≤ T i.succ from hle) fun heq => hlt.ne ?_
    refine SetLike.coe_injective ?_
    have := congrArg (fun T : IrreducibleCloseds _ => ι '' (T : Set _)) heq
    change ι '' (ι ⁻¹' s _) = ι '' (ι ⁻¹' s _) at this
    rwa [Set.image_preimage_eq_of_subset (hsub _), Set.image_preimage_eq_of_subset (hsub _)] at this
  let t : LTSeries (IrreducibleCloseds (Z.irreducibleComponent C hC)) := ⟨s.length, T, hT⟩
  have hne : (ι ⁻¹' O).Nonempty := by
    obtain ⟨o, ho, hon, hoC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
    obtain ⟨x, hxo, hxO⟩ := hd.inter_open_nonempty o ho hon
    obtain ⟨y, rfl⟩ := hι.symm ▸ hoC hxo
    exact ⟨y, hxO⟩
  calc (s.length : WithBot ℕ∞) = t.length := rfl
    _ ≤ topologicalKrullDim (Z.irreducibleComponent C hC) := t.length_le_krullDim
    _ = topologicalKrullDim (ι ⁻¹' O) :=
      (topologicalKrullDim_isOpen_eq (ι ≫ h) (hO.preimage ι.continuous) hne).symm
    _ ≤ topologicalKrullDim O :=
      (Set.restrictPreimage_isInducing O ι.isEmbedding.isInducing).topologicalKrullDim_le

/-- Corollary 25.1.1 from the conclusions of Theorem 22.1.1 over `k` and Nagata's theorem. Let `U` be a regular separated scheme of finite type over `k` with `dim U ≤ n`. Then there is an open immersion `j : U ⟶ W` over `k` into a regular scheme `W` proper over `k` such that `U` is dense in `W` and `W ∖ U` is an snc divisor of `W`. If `k` is perfect, `W` is smooth over `k`.

Step 1: Nagata's theorem gives `ι : U ⟶ Ū`, and `Z` is its scheme-theoretic image, the reduced closure of `U`, with `U` dense and open in `Z`. Step 2: the complement `E` of `U` is closed and nowhere dense and contains `Sing Z`. Step 3: conclusion (1) gives a strong resolution `σ : W ⟶ Z` of `(Z, E)`, an isomorphism over `U` (Proposition 8.1.4(1)) with `σ⁻¹(U)` dense (Proposition 8.1.4(2)). Step 4: `W` is proper over `k`, and smooth if `k` is perfect [RegSm]. -/
theorem ResolutionConclusionsOver.regularCompactification {n : ℕ} {k : Type u} [Field k]
    (h : ResolutionConclusionsOver n k) (hN : NagataCompactification.{u}) (U : Scheme.{u})
    (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hU : IsRegularScheme U) (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ IsRegularScheme W ∧ Dense (Set.range j) ∧
        (∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D) ∧
          (PerfectField k → Smooth g) := by
  obtain ⟨Y, ι, g, _, _, hιg⟩ := hN k U f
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

The open immersion is `j : U ⟶ W` over `k`, and the divisor is an ideal sheaf on `W` with support the complement of the range of `j`. Nagata's compactification theorem (`hN`) is a cited input, Appendix A.2.7. As in `resolution_of_statements`, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`) are a named hypothesis, and `k` may be any field. -/
theorem regularCompactification_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputsOver p n k)
    (hN : NagataCompactification.{u}) (U : Scheme.{u}) (f : U ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (hU : IsRegularScheme U)
    (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ IsRegularScheme W ∧ Dense (Set.range j) ∧
        (∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D) ∧
          (PerfectField k → Smooth g) :=
  (resolution_of_statements k h hin).regularCompactification hN U f hU hdim

/-- Corollary 25.1.2(b), smooth compactification over perfect fields. Let `k` be a perfect field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n`. Then every smooth separated scheme `U` of finite type over `k` with `dim U ≤ n` is a dense open subscheme of a smooth proper scheme `W` over `k` such that `W ∖ U` is an snc divisor.

A smooth scheme over a field is regular (`regularLocus_eq_univ_of_smooth`), so Corollary 25.1.1 applies. The hypotheses are those of `regularCompactification_of_statements`. -/
theorem smoothCompactification_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputsOver p n k)
    (hN : NagataCompactification.{u}) (U : Scheme.{u}) (f : U ⟶ Spec (.of k)) [Smooth f]
    [QuasiCompact f] [IsSeparated f] (hdim : topologicalKrullDim U ≤ n) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (j : U ⟶ W), IsOpenImmersion j ∧ j ≫ g = f ∧
      IsProper g ∧ Smooth g ∧ Dense (Set.range j) ∧
        ∃ D : W.IdealSheafData, (D.support : Set W) = (Set.range j)ᶜ ∧ IsSncDivisor D := by
  obtain ⟨W, g, j, hj, hjg, hg, -, hd, hD, hsm⟩ := regularCompactification_of_statements k h hin hN
    U f ((regularLocus_eq_univ_iff U).1 (regularLocus_eq_univ_of_smooth U f)) hdim
  exact ⟨W, g, j, hj, hjg, hg, hsm ‹_›, hd, hD⟩

end Singularity
