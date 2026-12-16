/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GradedNakayama
import Singularity.Frames.CubeCells
import Singularity.Statements.Embedded

/-!
# Homogeneous regular systems of parameters

This file is part of item PC.9 of Statement P on issue #1432, for Step 4 of the proof of Theorem 7.12 (the cell decomposition) of Volume 10. Let `R` be a regular local ring and `G` a set of elements of the maximal ideal `𝔪` that generates `𝔪`. A regular system of parameters of `R` can be chosen in `G`, and it can be chosen to contain any family of elements of `G` whose classes in the fibre `κ ⊗ 𝔪` are independent (`GradedNakayama.exists_isRegularSystemOfParameters`). The minimal generators chosen in `G` by the graded Nakayama lemma (`GradedNakayama.exists_generators_of_linearIndepOn`) have independent classes in the fibre, so there are at most `spanFinrank 𝔪` of them (`GradedNakayama.card_le_spanFinrank`), and `spanFinrank 𝔪 = dim R` since `R` is regular.

For a cube frame `C` and a homogeneous local subring `R` of the function field of `C` (`CubeFrame.IsHomogeneousRing`), take for `G` the elements of `𝔪` in a weight space of `C`: if `R` is regular, then it has a regular system of parameters made of elements of weight spaces of `C` (`CubeFrame.IsHomogeneousRing.exists_isRegularSystemOfParameters`). This is how the coordinates of a cell are made semi-invariant (the field `coord_mem_weight` of `CubeFrame.CellData`). Regularity is a hypothesis. In Step 4 it holds because the ring of a cell is the local ring at an snc point (`IsSncPointOf`, whose `IsSncAt` contains a regular system of parameters) of the boundary on the normalized blowup of `Frames/StableSncRefinement.lean`. A graded form of the residue field, a `p`-basis with homogeneous lifts, is not proved here: Step 4 does not use it, and a consumer that needs it would be a new item.

## Main results

* `Singularity.Algebra.GradedNakayama.exists_isRegularSystemOfParameters`: a regular system of parameters chosen in a generating set of the maximal ideal.
* `Singularity.LinkFrame.CubeFrame.IsHomogeneousRing.exists_isRegularSystemOfParameters`: a regular homogeneous ring has a regular system of parameters of homogeneous elements.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing TensorProduct

universe u

namespace Singularity

namespace Algebra.GradedNakayama

variable {R : Type*} [CommRing R]

/-- A finite subset of an ideal `I` of a Noetherian local ring whose classes in the fibre `κ ⊗ I` are independent has at most `spanFinrank I` elements: the fibre is spanned by the classes of `spanFinrank I` generators of `I`. -/
theorem card_le_spanFinrank [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} {t : Finset R}
    (ht : LinearIndepOn (ResidueField R) (fibreClass I) (t : Set R)) :
    t.card ≤ I.spanFinrank := by
  classical
  obtain ⟨u, hu, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian I)
  have hsp := span_fibreClass_eq_top (G := (u : Set R))
    (fun x hx => hspan ▸ Submodule.subset_span hx) hspan
  have h1 : Module.finrank (ResidueField R) (ResidueField R ⊗[R] I) ≤ u.card := by
    have := finrank_span_finset_le_card (R := ResidueField R) (u.image (fibreClass I))
    rw [Set.finrank, Finset.coe_image, hsp, finrank_top] at this
    exact this.trans Finset.card_image_le
  have h2 := ht.fintype_card_le_finrank
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at h2
  omega

/-- Let `R` be a regular local ring and `G ⊆ 𝔪` a set that generates the maximal ideal `𝔪`. Every `s ⊆ G` whose classes in the fibre `κ ⊗ 𝔪` are independent extends to a regular system of parameters of `R` contained in `G`. -/
theorem exists_isRegularSystemOfParameters [IsRegularLocalRing R] {G s : Set R}
    (hG : G ⊆ maximalIdeal R) (hspan : Ideal.span G = maximalIdeal R) (hsG : s ⊆ G)
    (hs : LinearIndepOn (ResidueField R) (fibreClass (maximalIdeal R)) s) :
    ∃ t : Finset R, (t : Set R) ⊆ G ∧ s ⊆ t ∧ IsRegularSystemOfParameters t := by
  obtain ⟨t, htG, hst, hfin, hspan', ht⟩ := exists_generators_of_linearIndepOn hG hspan hsG hs
  rw [← hfin.coe_toFinset] at htG hst hspan' ht
  refine ⟨hfin.toFinset, htG, hst, hspan', le_antisymm ?_ ?_⟩
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast card_le_spanFinrank ht
  · refine (ringKrullDim_le_spanFinrank_maximalIdeal R).trans ?_
    rw [← hspan']
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite
      hfin.toFinset.finite_toSet).trans_eq (Set.ncard_coe_finset _)

end Algebra.GradedNakayama

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- **Homogeneous regular parameters.** Let `R` be a regular local subring of the function field of the cube frame `C` that is homogeneous for `C`. Every family `s` of elements of the maximal ideal in weight spaces of `C`, with independent classes in the fibre `κ ⊗ 𝔪`, extends to a regular system of parameters of `R` whose members lie in weight spaces of `C`. -/
theorem IsHomogeneousRing.exists_isRegularSystemOfParameters (C : A.CubeFrame S)
    {R : LocalSubring C.frame.X.functionField} [IsRegularLocalRing R.toSubring]
    (hR : C.IsHomogeneousRing R) {s : Set R.toSubring}
    (hsm : ∀ q ∈ s, q ∈ maximalIdeal R.toSubring ∧
      ∃ l, (q : C.frame.X.functionField) ∈ C.frame.weight l)
    (hs : LinearIndepOn (ResidueField R.toSubring)
      (Algebra.GradedNakayama.fibreClass (maximalIdeal R.toSubring)) s) :
    ∃ t : Finset R.toSubring, IsRegularSystemOfParameters t ∧ s ⊆ t ∧
      ∀ q ∈ t, ∃ l, (q : C.frame.X.functionField) ∈ C.frame.weight l := by
  obtain ⟨t, htG, hst, ht⟩ := Algebra.GradedNakayama.exists_isRegularSystemOfParameters
    (G := {q : R.toSubring | q ∈ maximalIdeal R.toSubring ∧
      ∃ l, (q : C.frame.X.functionField) ∈ C.frame.weight l})
    (fun q hq => hq.1) (le_antisymm (Ideal.span_le.2 fun q hq => hq.1) hR) hsm hs
  exact ⟨t, ht, hst, fun q hq => (htG hq).2⟩

end LinkFrame.CubeFrame

end Singularity
