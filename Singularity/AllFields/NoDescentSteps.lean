/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Singularity.AllFields.FieldOfDefinition
import Singularity.AllFields.GenusOne
import Singularity.AllFields.NoDescent
import Singularity.AllFields.WeierstrassBaseChange

/-!
# Steps 1 to 4 of the proof of Proposition 23.3.5

Section 23.3 of Volume 10 of the handbook proves that the disjoint union `X = W(s) ⊔ W(a₀)` of two
elliptic curves over `K = 𝔽_p(t₁, t₂, ...)((s))` has no model over an F-finite separably placed
subfield `k₀ ⊆ K` (Proposition 23.3.5). Step 1 gives a smooth proper model `Y` over the algebraic
closure `k̄₀` of `k₀` in an algebraic closure `Ω` of `K`. This file proves Steps 2 to 4 for one
component, over any algebraically closed subfield `k` of an algebraically closed field `Ω`, then
assembles Steps 1 to 4 and Proposition 23.3.5.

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
* `exists_weierstrassModels_of_isPullback`: Steps 1 to 4. A model `X₀` over `k₀` of
  `W(J₁) ⊔ W(J₂)` gives Weierstrass equations over `k̄₀` whose base changes to `Ω` are changes of
  coordinates of `J₁` and `J₂`.
* `InfLaurent.not_descends_ellipticPair`: Proposition 23.3.5. `X = W(s) ⊔ W(a₀)` has no model
  over an F-finite separably placed subfield `k₀ ⊆ K`.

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

Step 1 of the book descends smoothness and properness of `X₀ ×_{k₀} k̄₀` along
`Spec Ω ⟶ Spec k̄₀`. Here only finite type and quasi-compactness are descended, which is all that
Steps 2 to 4 use; smooth and proper descent is `smooth_isProper_of_isPullback` in
`Singularity.AllFields.BaseChange`. A model of `X` over `k₀` is a scheme `X₀` over `k₀` and a
pullback square exhibiting `W(s) ⊔ W(a₀)` as `X₀ ×_{k₀} K` over `K`.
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

section Assembly

variable {K Ω : Type u} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (kb : Subfield Ω)
  [IsAlgClosed kb]

/-- One component in Steps 2 to 4: an open and closed `W(J) ⊆ X` gives a Weierstrass equation over
`k̄` whose base change to `Ω` is a change of coordinates of `J_Ω`. -/
private theorem exists_model_of_component (hconn : ConnectedRationalPointGeometricallyConnected.{u})
    (hdim : KrullDimBaseChangeField.{u}) (hproj : ProperDimOneIsProjective.{u})
    (hgen : GenusBaseChange.{u}) (hcurve : WeierstrassGenusOneCurve.{u})
    (hmodel : GenusOneWeierstrassModel.{u}) (hiso : WeierstrassIsoVariableChange.{u})
    (htr : WeierstrassTranslation.{u}) {Y XΩ X : Scheme.{u}} {fY : Y ⟶ Spec (.of kb)}
    [LocallyOfFiniteType fY] [QuasiCompact fY] {fXΩ : XΩ ⟶ Spec (.of Ω)} {qY : XΩ ⟶ Y}
    (h : IsPullback qY fXΩ fY (specOfSubfield kb)) {pX : X ⟶ Spec (.of K)} {fst : XΩ ⟶ X}
    (hX : IsPullback fst fXΩ pX (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
    (J : WeierstrassCurve K) [J.IsElliptic] (inc : weierstrassProj J ⟶ X) [IsOpenImmersion inc]
    (hinc : inc ≫ pX = weierstrassToSpec J) (hcl : IsClosed (Set.range inc)) :
    ∃ (E : WeierstrassCurve kb) (C : WeierstrassCurve.VariableChange Ω),
      C • E.map (algebraMap kb Ω) = J.map (algebraMap K Ω) := by
  have T0 := isPullback_weierstrassBaseChange J Ω
  let ι := hX.lift (weierstrassBaseChange J Ω ≫ inc) (weierstrassToSpec (J.map (algebraMap K Ω)))
    (by rw [Category.assoc, hinc, T0.w])
  have hι₁ : ι ≫ fst = weierstrassBaseChange J Ω ≫ inc := hX.lift_fst _ _ _
  have hι₂ : ι ≫ fXΩ = weierstrassToSpec (J.map (algebraMap K Ω)) := hX.lift_snd _ _ _
  have T : IsPullback (weierstrassBaseChange J Ω) ι inc fst :=
    IsPullback.of_bot (by rw [hι₂, hinc]; exact T0) hι₁.symm hX
  have : IsOpenImmersion ι := MorphismProperty.of_isPullback (P := @IsOpenImmersion) T ‹_›
  have hr : Set.range ι = fst ⁻¹' Set.range inc := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨weierstrassBaseChange J Ω w, by simp only [← Scheme.Hom.comp_apply, T.w]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback T y x hy
      exact ⟨w, hw⟩
  obtain ⟨hint, -, -⟩ := hcurve Ω (J.map (algebraMap K Ω))
  obtain ⟨D, fD, q, hq⟩ := exists_isPullback_of_isClosed_range kb hconn h ι
    (by rw [hr]; exact hcl.preimage fst.continuous)
  rw [hι₂] at hq
  obtain ⟨E, -, C, hC⟩ :=
    exists_variableChange_of_isPullback kb hdim hproj hgen hcurve hmodel hiso htr _ hq
  exact ⟨E, C, hC⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Steps 1 to 4 of the proof of Proposition 23.3.5.** Let `K ⊆ Ω` and `k̄ ⊆ Ω` be fields with
`Ω` and `k̄` algebraically closed, `k₀ → K` a field extension and `φ : k₀ → k̄` an embedding that
agrees with `k₀ → K → Ω`. Let `J₁`, `J₂` be Weierstrass equations over `K` with `Δ ≠ 0` and `X₀` a
scheme over `k₀` with `X₀ ×_{k₀} K ≅ W(J₁) ⊔ W(J₂)` over `K`. Then there are Weierstrass equations
`E₁`, `E₂` over `k̄` with `E_{i,Ω}` a change of coordinates of `J_{i,Ω}`.

Step 1: `Y = X₀ ×_{k₀} k̄` has `Y ×_{k̄} Ω ≅ X ×_K Ω`, so `Y` is of finite type and quasi-compact
over `k̄` by descent along `Spec Ω ⟶ Spec k̄`. Steps 2 to 4 for each component are
`exists_isPullback_of_isClosed_range` and `exists_variableChange_of_isPullback`, applied to
`W(J_{i,Ω}) = W(J_i) ×_K Ω`, open and closed in `X ×_K Ω`. -/
theorem exists_weierstrassModels_of_isPullback
    (hconn : ConnectedRationalPointGeometricallyConnected.{u})
    (hdim : KrullDimBaseChangeField.{u}) (hproj : ProperDimOneIsProjective.{u})
    (hgen : GenusBaseChange.{u}) (hcurve : WeierstrassGenusOneCurve.{u})
    (hmodel : GenusOneWeierstrassModel.{u}) (hiso : WeierstrassIsoVariableChange.{u})
    (htr : WeierstrassTranslation.{u}) {k₀ : Type u} [Field k₀] [Algebra k₀ K] (φ : k₀ →+* kb)
    (hφ : (algebraMap kb Ω).comp φ = (algebraMap K Ω).comp (algebraMap k₀ K))
    (J₁ J₂ : WeierstrassCurve K) [J₁.IsElliptic] [J₂.IsElliptic] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of k₀)} {g : weierstrassProj J₁ ⨿ weierstrassProj J₂ ⟶ X₀}
    (hg : IsPullback g (coprod.desc (weierstrassToSpec J₁) (weierstrassToSpec J₂)) f₀
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ K)))) :
    ∃ (E₁ E₂ : WeierstrassCurve kb) (C₁ C₂ : WeierstrassCurve.VariableChange Ω),
      C₁ • E₁.map (algebraMap kb Ω) = J₁.map (algebraMap K Ω) ∧
      C₂ • E₂.map (algebraMap kb Ω) = J₂.map (algebraMap K Ω) := by
  set pX := coprod.desc (weierstrassToSpec J₁) (weierstrassToSpec J₂) with hpX
  have hX := IsPullback.of_hasPullback pX (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  -- Step 1: `Y = X₀ ×_{k₀} k̄` and `Y ×_{k̄} Ω ≅ X ×_K Ω`
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k₀ K)) =
      specOfSubfield kb ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [specOfSubfield, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hφ]
  have big := hX.paste_horiz hg
  rw [hcomp] at big
  have hY := IsPullback.of_hasPullback f₀ (Spec.map (CommRingCat.ofHom φ))
  let qY := pullback.lift (pullback.fst pX _ ≫ g) (pullback.snd pX _ ≫ specOfSubfield kb)
    (big.w.trans (Category.assoc _ _ _).symm)
  have h : IsPullback qY (pullback.snd pX _) (pullback.snd f₀ (Spec.map (CommRingCat.ofHom φ)))
      (specOfSubfield kb) :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact big) (pullback.lift_snd _ _ _) hY
  have : CompactSpace (weierstrassProj J₁) :=
    QuasiCompact.compactSpace_of_compactSpace (weierstrassToSpec J₁)
  have : CompactSpace (weierstrassProj J₂) :=
    QuasiCompact.compactSpace_of_compactSpace (weierstrassToSpec J₂)
  have hU := (isCompl_range_inl_inr (weierstrassProj J₁) (weierstrassProj J₂)).sup_eq_top
  have : CompactSpace ↥(weierstrassProj J₁ ⨿ weierstrassProj J₂ : Scheme.{u}) := ⟨by
    rw [← Set.top_eq_univ, ← hU]
    exact (isCompact_range (Scheme.Hom.continuous _)).union
      (isCompact_range (Scheme.Hom.continuous _))⟩
  have : QuasiCompact pX := inferInstance
  have : LocallyOfFiniteType pX := by
    refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
      (coprodOpenCover.{u, 0} _ _) ?_
    rintro (⟨⟩ | ⟨⟩)
    · change LocallyOfFiniteType (coprod.inl ≫ pX)
      rw [hpX, coprod.inl_desc]
      infer_instance
    · change LocallyOfFiniteType (coprod.inr ≫ pX)
      rw [hpX, coprod.inr_desc]
      infer_instance
  have : LocallyOfFiniteType (pullback.snd f₀ (Spec.map (CommRingCat.ofHom φ))) :=
    MorphismProperty.of_isPullback_of_descendsAlong h.flip (specOfSubfield_faithfullyFlat kb)
      inferInstance
  have : QuasiCompact (pullback.snd f₀ (Spec.map (CommRingCat.ofHom φ))) :=
    MorphismProperty.of_isPullback_of_descendsAlong h.flip (specOfSubfield_faithfullyFlat kb)
      inferInstance
  -- Steps 2 to 4 for the two components
  have hcl₁ : IsClosed (Set.range
      (coprod.inl : weierstrassProj J₁ ⟶ weierstrassProj J₁ ⨿ weierstrassProj J₂)) := by
    rw [← (isCompl_range_inl_inr _ _).symm.compl_eq]
    exact Scheme.Hom.isOpenEmbedding _ |>.isOpen_range.isClosed_compl
  have hcl₂ : IsClosed (Set.range
      (coprod.inr : weierstrassProj J₂ ⟶ weierstrassProj J₁ ⨿ weierstrassProj J₂)) := by
    rw [← (isCompl_range_inl_inr _ _).compl_eq]
    exact Scheme.Hom.isOpenEmbedding _ |>.isOpen_range.isClosed_compl
  obtain ⟨E₁, C₁, h₁⟩ := exists_model_of_component kb hconn hdim hproj hgen hcurve hmodel hiso
    htr h hX J₁ coprod.inl (coprod.inl_desc _ _) hcl₁
  obtain ⟨E₂, C₂, h₂⟩ := exists_model_of_component kb hconn hdim hproj hgen hcurve hmodel hiso
    htr h hX J₂ coprod.inr (coprod.inr_desc _ _) hcl₂
  exact ⟨E₁, E₂, C₁, C₂, h₁, h₂⟩

end Assembly

/-- The algebraic closure `k̄₀` of a field `k₀` in an algebraically closed field `Ω`, as an
algebraically closed subfield of `Ω` algebraic over `k₀`. -/
private theorem exists_algebraicClosure_subfield (k₀ : Type u) {Ω : Type u} [Field k₀] [Field Ω]
    [IsAlgClosed Ω] (i : k₀ →+* Ω) :
    ∃ (kb : Subfield Ω) (_ : IsAlgClosed kb) (φ : k₀ →+* kb), (algebraMap kb Ω).comp φ = i ∧
      letI := φ.toAlgebra; Algebra.IsAlgebraic k₀ kb := by
  let := i.toAlgebra
  have hmem (x : k₀) : i x ∈ (algebraicClosure k₀ Ω).toSubfield :=
    (mem_algebraicClosure_iff (F := k₀)).2 (isAlgebraic_algebraMap x)
  refine ⟨_, (inferInstance : IsAlgClosure k₀ (algebraicClosure k₀ Ω)).isAlgClosed,
    i.codRestrict _ hmem, RingHom.ext fun _ ↦ rfl, ?_⟩
  let := (i.codRestrict _ hmem).toAlgebra
  refine ⟨fun x ↦ ?_⟩
  let f : (algebraicClosure k₀ Ω).toSubfield →ₐ[k₀] Ω :=
    { Subfield.subtype _ with commutes' := fun _ ↦ rfl }
  exact (isAlgebraic_algHom_iff f Subtype.val_injective).1
    ((mem_algebraicClosure_iff (F := k₀)).1 x.2)

section Proposition

variable (p : ℕ) [Fact p.Prime]

/-- The scheme `X = W(s) ⊔ W(a₀)` of Proposition 23.3.5, over `K = 𝔽_p(t₁, t₂, ...)((s))`. -/
noncomputable abbrev ellipticPair : Scheme.{0} :=
  weierstrassProj (weierstrassJ (InfLaurent.s p)) ⨿
    weierstrassProj (weierstrassJ (InfLaurent.a p 0))

/-- The structure morphism `X ⟶ Spec K` of `X = W(s) ⊔ W(a₀)`. -/
noncomputable abbrev ellipticPairToSpec : ellipticPair p ⟶ Spec (.of (InfLaurent p)) :=
  coprod.desc (weierstrassToSpec _) (weierstrassToSpec _)

variable {p}

/-- **Proposition 23.3.5 (a scheme that does not descend).** Let `K = 𝔽_p(t₁, t₂, ...)((s))` and
`a₀` be as in Theorem 23.3.3, and `X = W(s) ⊔ W(a₀)`. There is no F-finite subfield `k₀ ⊆ K` with
`K / k₀` separable and a scheme `X₀` over `k₀` with `X₀ ×_{k₀} K ≅ X` over `K`.

Steps 1 to 4 are `exists_weierstrassModels_of_isPullback`, over the algebraic closure `k̄₀` of `k₀`
in an algebraic closure `Ω` of `K`, and Steps 4 and 5 in coordinates are
`InfLaurent.not_weierstrassModels`. The hypotheses are the cited results of Appendix A.6.4, A.6.8
and A.6.9 that the proof uses, the named inputs of `Singularity.AllFields.GenusOne` and
`KrullDimBaseChangeField`. -/
theorem InfLaurent.not_descends_ellipticPair
    (hconn : ConnectedRationalPointGeometricallyConnected.{0})
    (hdim : KrullDimBaseChangeField.{0}) (hproj : ProperDimOneIsProjective.{0})
    (hgen : GenusBaseChange.{0}) (hcurve : WeierstrassGenusOneCurve.{0})
    (hmodel : GenusOneWeierstrassModel.{0}) (hiso : WeierstrassIsoVariableChange.{0})
    (htr : WeierstrassTranslation.{0}) {k₀ : Subfield (InfLaurent p)}
    (hsep : IsSeparablyPlaced p k₀) (hF : IsFFiniteField k₀ p) :
    ¬ ∃ (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Spec (.of k₀)) (g : ellipticPair p ⟶ X₀),
      IsPullback g (ellipticPairToSpec p) f₀ (specOfSubfield k₀) := by
  rintro ⟨X₀, f₀, g, hg⟩
  have := isElliptic_weierstrassJ (InfLaurent.s_ne_zero (p := p)) InfLaurent.s_ne_1728
  have := isElliptic_weierstrassJ (InfLaurent.a_zero_ne_zero (p := p)) InfLaurent.a_zero_ne_1728
  obtain ⟨kb, _, φ, hφ, halg⟩ := exists_algebraicClosure_subfield k₀
    ((algebraMap (InfLaurent p) (AlgebraicClosure (InfLaurent p))).comp (algebraMap k₀ _))
  obtain ⟨E₁, E₂, C₁, C₂, h₁, h₂⟩ := exists_weierstrassModels_of_isPullback kb hconn hdim hproj
    hgen hcurve hmodel hiso htr φ hφ _ _ hg
  let := φ.toAlgebra
  have : Algebra.IsAlgebraic k₀ kb := halg
  exact InfLaurent.not_weierstrassModels hsep hF (algebraMap kb _) hφ E₁ E₂ C₁ C₂ ⟨h₁, h₂⟩

end Proposition

end Singularity
