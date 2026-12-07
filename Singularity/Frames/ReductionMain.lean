/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.OneBlowupMain
import Singularity.Frames.Reduction

/-!
# The reduction theorem and its corollary

This file proves Theorem 8.5.1 of Volume 10 with Theorem 12.3.1 taken from its proof in `Singularity/Frames/OneBlowupMain.lean`, and Corollary 8.5.2: Statements M, F and C give `OB_n(k)`, and every variety of dimension at most `n` over an F-finite field has a strong resolution by one blowup along an ideal with the singular locus as support.

Corollary 8.5.2 is Proposition 8.4.3, Theorem 8.5.1 and Corollary 8.1.6. Proposition 8.4.3 enters as parts (a), (b) and (c) of Question 8.4.3, Theorem 8.5.1 as `oneBlowup_of_propertyRAt` with Statement P, and Theorem 12.3.1 through its named inputs `OneBlowupInputsFFiniteInDim` and `RegularLocalRingsFactorial`. Corollary 8.1.6 needs the singular locus of a variety to be closed, which is the hypothesis `RegularLocusOpenOverFields`, and to have empty interior. The second fact is proved here: a nonempty open set contains the generic point of an irreducible component, and the local ring there is a field, since the variety is reduced.

## Main results

* `oneBlowup_of_propertyRAt_of_inputs`: Theorem 8.5.1 from Statement P and the inputs of Theorem 12.3.1.
* `interior_compl_regularLocus_of_isReduced`: the singular locus of a reduced scheme has empty interior.
* `OneBlowupMonomialInDim.exists_isStrongResolution`: Corollary 8.1.6, `OB_n(k)` gives a strong resolution of every variety of dimension at most `n`.
* `oneBlowup_of_statements`: Corollary 8.5.2, Statements M, F and C give `OB_n(k)`.
* `exists_isStrongResolution_of_statements`: Corollary 8.5.2, Statements M, F and C give a strong resolution of every variety of dimension at most `n`.
* `linkPatchingInDim_of_statements`: the field `linkPatching` of `PatchedKernelsInDim` from Corollary 8.5.2.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

/-- Theorem 8.5.1 from Statement P, the abstract patching theorem and the inputs of Theorem 12.3.1: Steps 1 to 5 of its proof (`OneBlowupInputsFFiniteInDim`) and the factoriality of regular local rings. -/
theorem oneBlowup_of_propertyRAt_of_inputs {p n : ℕ} [Fact p.Prime]
    (hP : FramePatchingInDim.{u} p n) (hfac : RegularLocalRingsFactorial.{u})
    (hin : OneBlowup.OneBlowupInputsFFiniteInDim.{u} p n) : ReductionFFiniteInDim.{u} p n :=
  oneBlowup_of_propertyRAt hP (OneBlowup.strongResolutionOfGlobalR_of_inputs hfac hin)

/-- The singular locus of a reduced scheme has empty interior. A nonempty open set contains a point `x`, and with it the generic point of an irreducible component through `x`. The local ring at that generic point is a field, since the scheme is reduced, so it is regular. -/
theorem interior_compl_regularLocus_of_isReduced (X : Scheme.{u}) [IsReduced X] :
    interior (regularLocus X)ᶜ = ∅ := by
  by_contra h
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨Z, hZ, hxZ⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
  have hgen : closure {hZ.1.genericPoint} = Z := by
    have := hZ.1.isGenericPoint_genericPoint_closure
    rwa [(isClosed_of_mem_irreducibleComponents Z hZ).closure_eq] at this
  have hspec : hZ.1.genericPoint ⤳ x :=
    specializes_iff_mem_closure.2 (by rw [hgen]; exact hxZ (Set.mem_singleton x))
  have hη := hspec.mem_open isOpen_interior hx
  have hfield := isField_stalk_of_closure_mem_irreducibleComponents X _ (by rw [hgen]; exact hZ)
  have : IsRegularLocalRing (X.presheaf.stalk hZ.1.genericPoint) := by
    let := hfield.toField
    infer_instance
  exact interior_subset hη this

/-- Corollary 8.1.6, one blowup gives resolution. If `OB_n(k)` holds in the form `OneBlowupMonomialInDim n k`, then every variety over `k` of dimension at most `n` has a strong resolution. The boundary is the vanishing ideal of the singular locus, which is closed by `hopen` and has empty interior because a variety is reduced. -/
theorem OneBlowupMonomialInDim.exists_isStrongResolution {n : ℕ} {k : Type u} [Field k]
    (h : OneBlowupMonomialInDim.{u} n k) (hopen : RegularLocusOpenOverFields.{u})
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J := by
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have : IsReduced X := IsVariety.reduced (f := f)
  let Z : TopologicalSpace.Closeds X := ⟨(regularLocus X)ᶜ, (hopen k X f).isClosed_compl⟩
  have hB : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) = (regularLocus X)ᶜ := by
    simp [Z]
  obtain ⟨W, π, 𝔞, h𝔞, hbl, hreg, hprop, E, hE, hsnc, -⟩ :=
    h X f hX _ hB.ge (by rw [hB]; exact interior_compl_regularLocus_of_isReduced X) _ le_rfl
  exact ⟨W, π, 𝔞, ⟨hbl, (h𝔞.trans hB).le, hreg, hprop, E, by rw [hE, h𝔞], hsnc⟩⟩

/-- Corollary 8.5.2, first part. Assume Statements M, F and C over F-finite fields of characteristic `p` in dimension at most `n`, positive answers to parts (a), (b) and (c) of Question 8.4.3 (Proposition 8.4.3), Statement P, and the inputs of Theorem 12.3.1. Then `OB_n(k)` holds, with the monomial form of Theorem 8.5.1, for every F-finite field `k` of characteristic `p`. -/
theorem oneBlowup_of_statements {p n : ℕ} [Fact p.Prime] (hL : LinkInputsFFinite.{u} p n)
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n)
    (hfac : RegularLocalRingsFactorial.{u}) (hin : OneBlowup.OneBlowupInputsFFiniteInDim.{u} p n)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) : OneBlowupMonomialInDim.{u} n k :=
  oneBlowup_of_propertyRAt_of_inputs hP hfac hin k hk
    (propertyRAtInDim_of_linkInputs ha hb hc hL k hk)

/-- Corollary 8.5.2, second part. Under the hypotheses of `oneBlowup_of_statements`, and given that regular loci over fields are open, every variety of dimension at most `n` over an F-finite field of characteristic `p` has a strong resolution: one blowup along an ideal with the singular locus as support (Corollary 8.1.6). -/
theorem exists_isStrongResolution_of_statements {p n : ℕ} [Fact p.Prime]
    (hopen : RegularLocusOpenOverFields.{u}) (hL : LinkInputsFFinite.{u} p n)
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n)
    (hfac : RegularLocalRingsFactorial.{u}) (hin : OneBlowup.OneBlowupInputsFFiniteInDim.{u} p n)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J :=
  (oneBlowup_of_statements hL ha hb hc hP hfac hin k hk).exists_isStrongResolution hopen X f hX

/-- The field `linkPatching` of `PatchedKernelsInDim` from Corollary 8.5.2. Given parts (a), (b) and (c) of Question 8.4.3, Statement P, the inputs of Theorem 12.3.1 and open regular loci over fields, Statements M, F and C give a strong resolution of every integral variety of dimension at most `n` over an F-finite field of characteristic `p`. -/
theorem linkPatchingInDim_of_statements {p n : ℕ} [Fact p.Prime]
    (hopen : RegularLocusOpenOverFields.{u}) (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n)
    (hfac : RegularLocalRingsFactorial.{u}) (hin : OneBlowup.OneBlowupInputsFFiniteInDim.{u} p n) :
    LinkPatchingInDim.{u} p n :=
  fun hL k _ _ hk X f _ _ hX =>
    exists_isStrongResolution_of_statements hopen hL ha hb hc hP hfac hin k hk X f hX

end Singularity
