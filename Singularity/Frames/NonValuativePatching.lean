/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Singularity.Frames.ClosureFrame
import Singularity.Frames.CubeLink
import Singularity.Frames.StableIdeals
import Singularity.Link.Orbits

/-!
# Non valuative points and closure frames

This file proves the first step of the argument for P4 and P8 at the points of the link that are not valuative (Question 11.4.2 of Volume 10 of the handbook). Let `A = (X, π, c)` be a link frame and `w` a point of its link `L(A)` that is not valuative, with kernel point `ξ` (the support of `w`). Let `Z` be a closure frame of `A` along `Y`, the closure of `ξ` (Definition 11.4.8, `LinkFrame.ClosureFrame`), so that `ξ` is the generic point of `Y` and the image of the generic point `η` of the normalization `Ỹ`. Then, after rescaling so that `|π_Z| = e⁻¹`, the point `w` gives a valuative point `w'` of the link `L(Z)` over `w` (`LinkFrame.ClosureFrame.exists_isValuative_liesOver`).

The hypothesis that `w` is not valuative is not needed: if `w` were valuative, then `ξ` would be the generic point of `X` and `Y = X`, which a closure frame excludes.

## The proof

The seminorm of `w` is an absolute value on `κ(ξ_w)`, the fraction field of the local ring at the centre modulo the kernel, with valuation ring `κ(ξ_w)°`, and `w` is the morphism `Spec κ(ξ_w)° ⟶ X` (`BethPoint.toSpec`, Proposition 7.1.5). Write `g : Ỹ ⟶ X` for the normalization followed by the closed immersion of `Y`.

1. The morphism `Spec κ(ξ_w) ⟶ X` factors through `Ỹ`. It is a point `ξ` with a map `κ(ξ) → κ(ξ_w)` (`Scheme.SpecToEquivOfField`), and `κ(ξ) → κ_Ỹ(η)` is onto, since `𝒪_{X,ξ} → 𝒪_{Ỹ,η}` is (`LinkFrame.ClosureFrame.stalkMap_genericPoint_surjective`), so it is an isomorphism of fields.
2. The morphism `g` is finite, so it is universally closed, and the valuative criterion lifts `Spec κ(ξ_w)° ⟶ X` to `Ỹ`. The lift is a point `w₀` of `Ỹ^beth` over `w` (`BethPoint.liesOver_ofSpec`).
3. A point over `w` has a kernel point over `ξ` (`BethPoint.LiesOver.map_kernelPoint`). The only point of `Ỹ` over `ξ` is `η`, since the normalization is an isomorphism over a dense open subset of `Y`. So the kernel point of `w₀` is the generic point and `w₀` is valuative (`BethPoint.isValuative_of_kernelPoint_eq_genericPoint`).
4. The centre of `w` lies in `V(π)` and `ξ` does not, because `|π|_w = e⁻¹ ≠ 0` (Proposition 7.1.6(4)). So `Y ⊄ V(π)`, and the closure frame has `g⁻¹ V(π) ⊆ V(π_Z)`, so the centre of `w₀` lies in `V(π_Z)` and `|π_Z|_{w₀} < 1`. As `π_Z` is invertible and `w₀` is valuative, `|π_Z|_{w₀} > 0`. The retraction of Proposition 7.3.6(3) (`BethPoint.linkRetraction`) moves `w₀` to the link by a power `s > 0`, and `w₀^s` lies over `w^s`.

## Main results

* `Singularity.BethPoint.LiesOver.map_kernelPoint`: a point over `w` has its kernel point over the kernel point of `w`.
* `Singularity.BethPoint.isValuative_of_kernelPoint_eq_genericPoint`: a point of an integral scheme whose kernel point is the generic point is valuative.
* `Singularity.BethPoint.LiesOver.rpowPos`: `w'^s` lies over `w^s` when `w'` lies over `w`.
* `Singularity.LinkFrame.ClosureFrame.exists_isValuative_liesOver`: the valuative point of `L(Z)` over a power of `w`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- Two points of an affine open set `V` that lie in the same basic open sets of sections over `V` are equal. -/
theorem eq_of_forall_mem_basicOpen_iff {V : X.Opens} (hV : IsAffineOpen V) {y z : X} (hy : y ∈ V)
    (hz : z ∈ V) (h : ∀ s : Γ(X, V), y ∈ X.basicOpen s ↔ z ∈ X.basicOpen s) : y = z := by
  refine Inseparable.eq (inseparable_iff_forall_isOpen.2 fun O hO => ⟨fun hyO => ?_, fun hzO => ?_⟩)
  · obtain ⟨s, hs, hys⟩ := hV.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨y, hyO⟩ hy
    exact hs ((h s).1 hys)
  · obtain ⟨s, hs, hzs⟩ := hV.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨z, hzO⟩ hz
    exact hs ((h s).2 hzs)

/-- If `w'` lies over `w` for `f : Y ⟶ X`, then `f` maps the kernel point of `w'` to the kernel point of `w`: a section `s` near the centre of `w` does not vanish at `f(ξ_{w'})` exactly when `|f^* s|_{w'} = |s|_w ≠ 0`. -/
theorem LiesOver.map_kernelPoint {f : Y ⟶ X} {w' : BethPoint Y} {w : BethPoint X}
    (h : w'.LiesOver f w) : f w'.kernelPoint = w.kernelPoint := by
  obtain ⟨hc, hs⟩ := h
  obtain ⟨V, hxV⟩ := exists_affineOpens_mem w.centre
  have hzV : w'.centre ∈ f ⁻¹ᵁ (V : X.Opens) := by
    change f w'.centre ∈ (V : X.Opens)
    rw [hc]
    exact hxV
  obtain ⟨_, ⟨V', hV', rfl⟩, hzV', hle⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hzV (f ⁻¹ᵁ (V : X.Opens)).isOpen
  have hle' : V' ≤ f ⁻¹ᵁ (V : X.Opens) := hle
  have hk' : w'.kernelPoint ∈ V' := w'.kernelPoint_mem hV' hzV'
  refine eq_of_forall_mem_basicOpen_iff V.2 (hle' hk') (w.kernelPoint_mem V.2 hxV) fun s => ?_
  rw [w.kernelPoint_mem_basicOpen_iff V.2 hxV, ← hs (V : X.Opens) hxV s,
    ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen,
    ← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hle') w'.centre hzV',
    ← w'.kernelPoint_mem_basicOpen_iff hV' hzV', Scheme.basicOpen_res]
  exact ⟨fun h => ⟨hk', h⟩, fun h => h.2⟩

/-- A point of `X^beth`, for an integral scheme `X`, whose kernel point is the generic point is valuative: a germ `b = s_x` with `|b|_w = 0` has `ξ_w` outside the basic open set of `s`, which is then empty, so `s = 0`. -/
theorem isValuative_of_kernelPoint_eq_genericPoint [IsIntegral X] (w : BethPoint X)
    (h : w.kernelPoint = genericPoint X) : w.IsValuative := by
  intro b hb
  obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq b
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have hle' : V ≤ U := hle
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hle') w.centre hxV] at hb ⊢
  have hne : w.kernelPoint ∉ X.basicOpen (X.presheaf.map (homOfLE hle').op s) := by
    rw [w.kernelPoint_mem_basicOpen_iff hV hxV, not_not]
    exact hb
  have hbot : X.basicOpen (X.presheaf.map (homOfLE hle').op s) = ⊥ := by
    by_contra hne'
    refine hne ?_
    rw [h]
    exact ((genericPoint_spec X).mem_open_set_iff (X.basicOpen _).isOpen).2
      (by simpa using (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hne')
  rw [basicOpen_eq_bot_iff] at hbot
  rw [hbot, map_zero]

/-- If `w'` lies over `w` for `f`, then `w'^s` lies over `w^s`. -/
theorem LiesOver.rpowPos {f : Y ⟶ X} {w' : BethPoint Y} {w : BethPoint X} (h : w'.LiesOver f w)
    {s : ℝ} (hs : 0 < s) : (w'.rpowPos s hs).LiesOver f (w.rpowPos s hs) := by
  obtain ⟨hc, h⟩ := h
  exact ⟨hc, fun U hU t => congrArg (· ^ s) (h U hU t)⟩

/-- A power `w^s` of a valuative point is valuative. -/
theorem IsValuative.rpowPos {w : BethPoint X} (hw : w.IsValuative) {s : ℝ} (hs : 0 < s) :
    (w.rpowPos s hs).IsValuative := fun f hf =>
  hw f ((Real.rpow_eq_zero (apply_nonneg _ _) hs.ne').1 hf)

end BethPoint

namespace LinkFrame

namespace ClosureFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} (C : A.ClosureFrame)

/-- The only point of the normalization `Ỹ` over the image `ξ` of its generic point `η` is `η`: the closed immersion of `Y` is injective, and the normalization is an isomorphism over a dense open subset of `Y`, which contains the image of `η`. -/
theorem eq_genericPoint_of_map_eq {y : C.frame.X}
    (hy : (C.ν ≫ C.ideal.subschemeι) y = (C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X)) :
    y = genericPoint C.frame.X := by
  obtain ⟨U, -, hU, hiso⟩ := C.isNormalization.birational
  have hη : genericPoint C.frame.X ∈ C.ν ⁻¹ᵁ U :=
    ((genericPoint_spec _).mem_open_set_iff (C.ν ⁻¹ᵁ U).isOpen).2 (by simpa using hU.nonempty)
  have hν : C.ν y = C.ν (genericPoint C.frame.X) :=
    C.ideal.subschemeι.isClosedEmbedding.injective hy
  have hyU : y ∈ C.ν ⁻¹ᵁ U := by
    change C.ν y ∈ U
    rw [hν]
    exact hη
  let a : (C.ν ⁻¹ᵁ U : Scheme.{u}) := ⟨y, hyU⟩
  let b : (C.ν ⁻¹ᵁ U : Scheme.{u}) := ⟨genericPoint C.frame.X, hη⟩
  have hab : (C.ν ∣_ U) a = (C.ν ∣_ U) b :=
    Subtype.ext (by rw [morphismRestrict_base_coe, morphismRestrict_base_coe]; exact hν)
  exact congrArg Subtype.val ((C.ν ∣_ U).isOpenEmbedding.injective hab)

/-- The morphism `Spec κ(ξ_w) ⟶ X` of a point `w` whose kernel point is the image of the generic point `η` of `Ỹ` factors through `Ỹ`: the residue field of `X` at `ξ` maps onto, hence isomorphically to, the residue field of `Ỹ` at `η`. -/
theorem exists_comp_eq_toSpecField (w : BethPoint A.X)
    (hξ : (C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X) = w.kernelPoint) :
    ∃ i : Spec (.of w.ValuationField) ⟶ C.frame.X,
      i ≫ C.ν ≫ C.ideal.subschemeι = w.toSpecField := by
  set g := C.ν ≫ C.ideal.subschemeι with hg
  set η := genericPoint C.frame.X
  have hbij : Function.Bijective (g.residueFieldMap η).hom := by
    refine ⟨(g.residueFieldMap η).hom.injective, fun y => ?_⟩
    obtain ⟨b, rfl⟩ := C.frame.X.residue_surjective η y
    obtain ⟨a, rfl⟩ := C.stalkMap_genericPoint_surjective b
    exact ⟨A.X.residue _ a, by
      rw [← CommRingCat.comp_apply, Scheme.residue_residueFieldMap, CommRingCat.comp_apply]⟩
  have key : ∀ p : Σ x : A.X, A.X.residueField x ⟶ CommRingCat.of w.ValuationField,
      p.1 = g η → ∃ i : Spec (.of w.ValuationField) ⟶ C.frame.X,
        i ≫ g = Spec.map p.2 ≫ A.X.fromSpecResidueField p.1 := by
    rintro ⟨x, φ⟩ (hx : x = g η)
    subst hx
    let e := RingEquiv.ofBijective _ hbij
    refine ⟨Spec.map (CommRingCat.ofHom (φ.hom.comp e.symm.toRingHom)) ≫
      C.frame.X.fromSpecResidueField η, ?_⟩
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    change φ.hom (e.symm (e a)) = φ.hom a
    rw [e.symm_apply_apply]
  obtain ⟨i, hi⟩ := key (Scheme.SpecToEquivOfField _ _ w.toSpecField) hξ.symm
  exact ⟨i, hi.trans ((Scheme.SpecToEquivOfField _ _).symm_apply_apply w.toSpecField)⟩

/-- A point `w` of `X^beth` whose kernel point is the image of the generic point of `Ỹ` lifts to a point `w₀` of `Ỹ^beth` over `w` whose kernel point is the generic point, by the valuative criterion for the finite morphism `Ỹ ⟶ X`. -/
theorem exists_liesOver_kernelPoint_eq (w : BethPoint A.X)
    (hξ : (C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X) = w.kernelPoint) :
    ∃ w₀ : BethPoint C.frame.X, w₀.LiesOver (C.ν ≫ C.ideal.subschemeι) w ∧
      w₀.kernelPoint = genericPoint C.frame.X := by
  obtain ⟨i, hi⟩ := C.exists_comp_eq_toSpecField w hξ
  have := C.isNormalization.isFinite
  have hE : ValuativeCriterion.Existence (C.ν ≫ C.ideal.subschemeι) := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) (C.ν ≫ C.ideal.subschemeι) := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  let S : ValuativeCommSq (C.ν ≫ C.ideal.subschemeι) :=
    { R := w.valuationRing
      K := w.ValuationField
      i₁ := i
      i₂ := w.toSpec
      commSq := ⟨hi.trans w.map_toSpec.symm⟩ }
  have := hE S
  have hl : S.commSq.lift ≫ C.ν ≫ C.ideal.subschemeι = w.toSpec := S.commSq.fac_right
  have hw₀ := BethPoint.liesOver_ofSpec w S.commSq.lift hl
  refine ⟨_, hw₀, C.eq_genericPoint_of_map_eq ?_⟩
  rw [hw₀.map_kernelPoint, hξ]

/-- **The first step of Question 11.4.2** of Volume 10 (item P.d1 of the plan for Statement P). Let `w` be a point of the link `L(A)` with kernel point `ξ`, and `Z` a closure frame of `A` along the closure `Y` of `ξ`, that is with `ξ` the image of the generic point of `Ỹ`. Then there are `s > 0` and a valuative point `w'` of the link `L(Z)` over `w^s`: the point `w`, read on `Ỹ` and rescaled so that `|π_Z| = e⁻¹`. -/
theorem exists_isValuative_liesOver (w : A.Link)
    (hξ : (C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X) = w.kernelPoint) :
    ∃ (w' : C.frame.Link) (s : ℝ) (hs : 0 < s), w'.IsValuative ∧
      w'.LiesOver (C.ν ≫ C.ideal.subschemeι) (w.rpowPos s hs) := by
  obtain ⟨w₀, hw₀, hk⟩ := C.exists_liesOver_kernelPoint_eq w.toBethPoint hξ
  have hval : w₀.IsValuative := w₀.isValuative_of_kernelPoint_eq_genericPoint hk
  have hπ : w.idealNorm A.boundary = Real.exp (-1) := w.idealNorm_boundary
  have hξπ : w.kernelPoint ∉ A.boundary.support := fun h =>
    (Real.exp_pos (-1)).ne' (hπ ▸ (w.idealNorm_eq_zero_iff_kernelPoint_mem A.boundary).2 h)
  have hY : ¬ (C.ideal.support : Set A.X) ⊆ A.boundary.support := by
    intro h
    refine hξπ (h ?_)
    have hmem : C.ideal.subschemeι (C.ν (genericPoint C.frame.X)) ∈
        Set.range C.ideal.subschemeι := ⟨_, rfl⟩
    rw [C.ideal.range_subschemeι] at hmem
    rw [← hξ]
    exact hmem
  have hcentre : w₀.centre ∈ C.frame.boundary.support := by
    refine C.boundary_support hY ?_
    change (C.ν ≫ C.ideal.subschemeι) w₀.centre ∈ A.boundary.support
    rw [hw₀.1]
    refine w.toBethPoint.idealNorm_lt_one_iff.1 ?_
    rw [hπ]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  have hlt : w₀.idealNorm C.frame.boundary < 1 := w₀.idealNorm_lt_one_iff.2 hcentre
  have hpos : 0 < w₀.idealNorm C.frame.boundary := by
    obtain ⟨a, ha, hspan⟩ := C.frame.boundary_invertible w₀.centre
    have hmem : a ∈ stalkIdeal C.frame.boundary w₀.centre := hspan ▸ Ideal.mem_span_singleton_self a
    have hne : w₀.seminorm a ≠ 0 := fun h0 => nonZeroDivisors.ne_zero ha (hval a h0)
    exact ((apply_nonneg _ _).lt_of_ne hne.symm).trans_le (w₀.seminorm_le_idealNorm hmem)
  have hband : w₀ ∈ BethPoint.band C.frame.boundary := ⟨hpos, hlt⟩
  refine ⟨BethPoint.linkRetraction C.frame.boundary ⟨w₀, hband⟩,
    BethPoint.linkExponent C.frame.boundary w₀, BethPoint.linkExponent_pos hband, ?_, ?_⟩
  · rw [BethPoint.linkRetraction_toBethPoint_eq]
    exact hval.rpowPos _
  · rw [BethPoint.linkRetraction_toBethPoint_eq]
    exact hw₀.rpowPos _

end ClosureFrame

end LinkFrame

end Singularity
