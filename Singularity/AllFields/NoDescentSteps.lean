/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Singularity.AllFields.FieldOfDefinition
import Singularity.AllFields.GenusOne
import Singularity.AllFields.WeierstrassBaseChange

/-!
# Steps 2 to 4 of the proof of Proposition 23.3.5

Section 23.3 of Volume 10 of the handbook proves that the disjoint union `X = W(s) ⊔ W(a₀)` of two
elliptic curves over `K = 𝔽_p(t₁, t₂, ...)((s))` has no model over an F-finite separably placed
subfield `k₀ ⊆ K` (Proposition 23.3.5). Step 1 gives a smooth proper model `Y` over the algebraic
closure `k̄₀` of `k₀` in an algebraic closure `Ω` of `K`. This file proves Steps 2 to 4 for one
component, over any algebraically closed subfield `k` of an algebraically closed field `Ω`.

Step 2: a connected open and closed subscheme `W` of `Y_Ω = Y ×_k Ω` is the base change of a
connected component `D` of `Y`. Steps 3 and 4: if `W` is the plane cubic `W(E')` of a Weierstrass
equation `E'` over `Ω` with `Δ ≠ 0`, then `E'` is a change of coordinates of a Weierstrass
equation with coefficients in `k`.

## Main results

* `isOpen_connectedComponent_of_noetherianSpace`: in a Noetherian space every connected component
  is open.
* `exists_isPullback_of_isClosed_range`: Step 2, the component `D`. It uses Appendix A.6.8(a),
  `ConnectedRationalPointGeometricallyConnected`.
* `exists_variableChange_of_isPullback`: Steps 3 and the first half of Step 4, the Weierstrass
  equation of `D` over `k` and the change of coordinates over `Ω`. It uses Appendix A.6.4,
  `KrullDimBaseChangeField`, and Appendix A.6.8(b), (c) and A.6.9(c) to (f), the named inputs of
  `Singularity.AllFields.GenusOne`.

## Where the Lean statement differs from the book

Step 3 of the book proves that `D` is integral since its local rings are regular, hence domains,
and `D` is connected. Here `D` is irreducible as the image of the integral scheme `W(E')` under
the surjective projection `W(E') ⟶ D`, and reduced since reducedness descends along the
faithfully flat projection (`isVariety_of_isPullback_specOfSubfield`). The `k`-rational point of
`D` in Step 2 is the point of a closed point, `pointOfClosedPoint`, which needs `k` algebraically
closed, as in the book.

Step 4 of the book compares `j`-invariants. Here the conclusion is the change of coordinates
`C • E.map (algebraMap k Ω) = E'` itself, from which `InfLaurent.not_weierstrassModels` reads off
the `j`-invariants.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace Singularity

/-- In a Noetherian topological space every connected component is open. The complement of the
component of `x` is the union of the irreducible components disjoint from it, a finite union of
closed sets: an irreducible component is connected, so it lies in the component of `x` as soon as
it meets it. -/
theorem isOpen_connectedComponent_of_noetherianSpace {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (x : X) : IsOpen (connectedComponent x) := by
  have hc : (connectedComponent x)ᶜ =
      ⋃₀ {Z ∈ irreducibleComponents X | Disjoint Z (connectedComponent x)} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
        Set.disjoint_left.2 fun z hz1 hz2 ↦ hy ?_⟩, mem_irreducibleComponent⟩
      rw [connectedComponent_eq hz2]
      exact (isIrreducible_irreducibleComponent (x := y)).isPreirreducible.isPreconnected
        |>.subset_connectedComponent hz1 mem_irreducibleComponent
    · rintro ⟨Z, ⟨-, hZ⟩, hyZ⟩
      exact Set.disjoint_left.1 hZ hyZ
  rw [← isClosed_compl_iff, hc]
  exact (NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ ↦ hZ.1).isClosed_sUnion
    fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1

section Step2

variable {Ω : Type u} [Field Ω] (k : Subfield Ω) [IsAlgClosed k]

/-- **Step 2 of the proof of Proposition 23.3.5**, the components. Let `k ⊆ Ω` be fields with `k`
algebraically closed, `Y` a scheme of finite type over `k` and `Y_Ω = Y ×_k Ω`. Let
`ι : W ⟶ Y_Ω` be an open immersion of a connected scheme with closed image. Then `W` is the base
change `D ×_k Ω` of a scheme `D` over `k`: the connected component of `Y` under the image of `W`.

The component `D` is open, since `Y` is Noetherian, closed, and nonempty, so it has a closed
point, a `k`-rational point since `k` is algebraically closed. Being connected, `D` is
geometrically connected by Appendix A.6.8(a), the hypothesis `hconn`. So `D_Ω` is connected, open
and closed in `Y_Ω`, and it meets the connected open and closed image of `W`: the two are equal. -/
theorem exists_isPullback_of_isClosed_range
    (hconn : ConnectedRationalPointGeometricallyConnected.{u}) {Y YΩ W : Scheme.{u}}
    {fY : Y ⟶ Spec (.of k)} {fYΩ : YΩ ⟶ Spec (.of Ω)} {qY : YΩ ⟶ Y}
    [LocallyOfFiniteType fY] [QuasiCompact fY] (h : IsPullback qY fYΩ fY (specOfSubfield k))
    (ι : W ⟶ YΩ) [IsOpenImmersion ι] (hι : IsClosed (Set.range ι)) [ConnectedSpace W] :
    ∃ (D : Scheme.{u}) (fD : D ⟶ Spec (.of k)) (q : W ⟶ D),
      IsPullback q (ι ≫ fYΩ) fD (specOfSubfield k) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace fY
  have : IsNoetherian Y := {}
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  set C := connectedComponent (qY (ι w)) with hC
  have hCo : IsOpen C := isOpen_connectedComponent_of_noetherianSpace _
  let U : Y.Opens := ⟨C, hCo⟩
  -- a rational point of `U`
  obtain ⟨x, hxC, hx⟩ := isClosed_connectedComponent.exists_closed_singleton
    (⟨_, mem_connectedComponent⟩ : C.Nonempty)
  have hxU : IsClosed ({⟨x, hxC⟩} : Set U) := by
    convert hx.preimage U.ι.continuous using 1
    ext ⟨y, hy⟩
    exact Subtype.ext_iff
  have hUc : ConnectedSpace U :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := qY (ι w)))
  have hG := hconn k U (U.ι ≫ fY) (pointOfClosedPoint _ _ hxU) (pointOfClosedPoint_comp _ _ _)
    hUc
  have hP : IsPullback (qY ∣_ U) ((qY ⁻¹ᵁ U).ι ≫ fYΩ) (U.ι ≫ fY) (specOfSubfield k) :=
    (isPullback_morphismRestrict qY U).paste_vert h
  have hV : ConnectedSpace (qY ⁻¹ᵁ U) :=
    hG.geometrically_connectedSpace (specOfSubfield k) _ _ hP
  -- the image of `W` is `qY⁻¹(C)`
  have hT : Set.range (qY ⁻¹ᵁ U).ι = qY ⁻¹' C := by
    rw [Scheme.Opens.range_ι]
    rfl
  have hwT : ι w ∈ qY ⁻¹' C := mem_connectedComponent
  have hST : Set.range ι = Set.range (qY ⁻¹ᵁ U).ι := by
    apply subset_antisymm
    · rw [hT]
      exact (isConnected_range ι.continuous).isPreconnected.subset_isClopen
        ⟨isClosed_connectedComponent.preimage qY.continuous, hCo.preimage qY.continuous⟩
        ⟨ι w, ⟨w, rfl⟩, hwT⟩
    · refine (isConnected_range (qY ⁻¹ᵁ U).ι.continuous).isPreconnected.subset_isClopen
        ⟨hι, ι.isOpenEmbedding.isOpen_range⟩ ⟨ι w, ?_, ⟨w, rfl⟩⟩
      rw [hT]
      exact hwT
  let e := IsOpenImmersion.isoOfRangeEq ι (qY ⁻¹ᵁ U).ι hST
  refine ⟨U, U.ι ≫ fY, e.hom ≫ qY ∣_ U, hP.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) ?_ (by simp) (by simp)⟩
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_inv_fac]

end Step2

section Step34

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (k : Subfield Ω) [IsAlgClosed k]

/-- **Step 3 and the first half of Step 4 of the proof of Proposition 23.3.5**. Let `k ⊆ Ω` be
algebraically closed fields, `E'` a Weierstrass equation over `Ω` with `Δ ≠ 0` and `D` a scheme
over `k` with `D ×_k Ω ≅ W(E')` over `Ω`. Then there are a Weierstrass equation `E` over `k` with
`Δ ≠ 0` and a change of coordinates `C` over `Ω` with `C • E = E'`.

Step 3: `D` is smooth and proper over `k` by descent along `Spec Ω ⟶ Spec k`. It is integral of
dimension `1`, since `W(E')` is (Appendix A.6.9(c), `hcurve`) and dimension is invariant under
field extension (Appendix A.6.4, `hdim`), so it is projective (Appendix A.6.8(b), `hproj`) and of
genus `1` (Appendix A.6.8(c), `hgen`). A closed point is `k`-rational, so `D ≅ W(E)` for a
Weierstrass equation `E` over `k` (Appendix A.6.9(d), `hmodel`).

Step 4: base change gives an isomorphism `χ : W(E') ≅ W(E)_Ω = W(E_Ω)` over `Ω`. A translation of
`W(E_Ω)` (Appendix A.6.9(f), `htr`) moves the image of the point at infinity of `W(E')` to the
point at infinity, and an isomorphism fixing the points at infinity is a change of coordinates
(Appendix A.6.9(e), `hiso`). -/
theorem exists_variableChange_of_isPullback (hdim : KrullDimBaseChangeField.{u})
    (hproj : ProperDimOneIsProjective.{u}) (hgen : GenusBaseChange.{u})
    (hcurve : WeierstrassGenusOneCurve.{u}) (hmodel : GenusOneWeierstrassModel.{u})
    (hiso : WeierstrassIsoVariableChange.{u}) (htr : WeierstrassTranslation.{u})
    (E' : WeierstrassCurve Ω) [E'.IsElliptic] {D : Scheme.{u}} {fD : D ⟶ Spec (.of k)}
    {q : weierstrassProj E' ⟶ D}
    (hq : IsPullback q (weierstrassToSpec E') fD (specOfSubfield k)) :
    ∃ E : WeierstrassCurve k, E.IsElliptic ∧
      ∃ C : WeierstrassCurve.VariableChange Ω, C • E.map (algebraMap k Ω) = E' := by
  obtain ⟨⟨hs, -⟩, -⟩ := specOfSubfield_faithfullyFlat k
  have : Smooth (weierstrassToSpec E') := smooth_weierstrassToSpec E'
  have : Smooth fD := MorphismProperty.of_isPullback_of_descendsAlong hq.flip
    (specOfSubfield_faithfullyFlat k) inferInstance
  have : IsProper fD := MorphismProperty.of_isPullback_of_descendsAlong hq.flip
    (specOfSubfield_faithfullyFlat k) inferInstance
  have : Surjective q := MorphismProperty.of_isPullback hq.flip hs
  -- Step 3: `D` is a smooth projective curve of genus one
  obtain ⟨hint, hdim1, hgen1⟩ := hcurve Ω E'
  have : IsVariety (weierstrassProj E') (weierstrassToSpec E') :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨hvar, hdimD⟩ := isVariety_of_isPullback_specOfSubfield hdim hq
  have : IrreducibleSpace D := Function.Surjective.irreducibleSpace q.continuous q.surjective
  have : IsReduced D := hvar.reduced
  have : IsIntegral D := isIntegral_of_irreducibleSpace_of_isReduced D
  have hdD : topologicalKrullDim D = 1 := hdimD.trans hdim1
  have hg : genus fD = 1 := (hgen k Ω D _ fD (weierstrassToSpec E') q inferInstance hq).symm.trans
    hgen1
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace fD
  have : Nonempty D := ⟨q (weierstrassInfinity E' (Classical.arbitrary _))⟩
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := D))
  obtain ⟨E, hE, φ, hφ, -⟩ := hmodel k D fD (pointOfClosedPoint fD x hx)
    (pointOfClosedPoint_comp fD x hx) inferInstance (hproj k D fD inferInstance hdD)
    inferInstance hdD hg
  -- Step 4: `W(E') ≅ W(E)_Ω`, then a translation and a change of coordinates
  have h1 : IsPullback (q ≫ φ.hom) (weierstrassToSpec E') (weierstrassToSpec E)
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) :=
    hq.of_iso (Iso.refl _) φ (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [hφ])
      (by simp [specOfSubfield])
  let χ := h1.isoIsPullback _ _ (isPullback_weierstrassBaseChange E Ω)
  have hχ : χ.hom ≫ weierstrassToSpec (E.map (algebraMap k Ω)) = weierstrassToSpec E' :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  obtain ⟨τ, hτ, hPτ⟩ := htr Ω (E.map (algebraMap k Ω)) (weierstrassInfinity E' ≫ χ.hom)
    (by rw [Category.assoc, hχ, weierstrassInfinity_comp])
  obtain ⟨C, hC⟩ := hiso Ω E' (E.map (algebraMap k Ω)) (χ ≪≫ τ) (by simp [hτ, hχ])
    (by simpa using hPτ)
  exact ⟨E, hE, C⁻¹, by rw [← hC, inv_smul_smul]⟩

end Step34

end Singularity
