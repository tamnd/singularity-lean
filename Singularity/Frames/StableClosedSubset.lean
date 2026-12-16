/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureFrame

/-!
# Torus stable closed subsets of a link frame

Proposition 11.2.3(2) of Volume 10 of the handbook for an integral closed subset `Z` of the variety `X` of a link frame `A`, with `n(Z)` and `j(Z)` computed from `k(Z)`: `n(Z) ≤ n(A)` and `j(Z) ≤ j(A)`, and if `Z` is torus stable, `n(Z) + j(Z) = dim Z` and `n(Z) + j(Z) < n(A) + j(A)` if `Z ≠ X`.

## The choices

`Z` is the closed subscheme of an ideal sheaf `I` of `X` that is integral; it is torus stable if `I` is invariant (`LinkFrame.IsInvariant`). Let `ξ` be the image in `X` of the generic point of `Z`, `U` the torus stable affine open set `U_ξ` of the frame, `σ : Γ(U) → K(X)` and `ρ : Γ(U) → k(Z)` the maps to the function fields. The weight subgroup `k(Z)_ℓ` is the set of `y` with `y ρ(b) = ρ(a)` for sections `a`, `b` with `σ(a) ∈ K_{ℓ+ν}`, `σ(b) ∈ K_ν` and `ρ(b) ≠ 0` (`LinkFrame.closedWeight`). These are the quotients of homogeneous elements of the graded domain `Γ(U) / P` of the book, where `P` is the prime of `Z ∩ U`. They form a weight family (`IsWeightFamily`), `k(Z)^T = k(Z)_0`, and `n(Z)` and `j(Z)` are defined from them as for a link frame (`LinkFrame.closedN`, `LinkFrame.closedJ`).

## The proof

A nonzero element of `k(Z)_ℓ` is a quotient of images of sections with weights `ℓ + ν` and `ν` in `K`, so `ℓ` lies in `M_X` and `j(Z) ≤ j(A)`. An element `y` of `k(Z)^T` is `ρ(a) / ρ(b)` with `σ(a)` and `σ(b)` in the same `K_ν`; the germ of `b` at `ξ` is a unit, as its image in `k(Z)` is not zero, so `y` is the image of the element `a / b` of `𝒪_{X,ξ}`, which lies in `K^T`. Hence `k(Z)^T` is the image of a `k`-subalgebra of `K^T` and `n(Z) ≤ n(A)`.

If `I` is invariant, the `k(Z)_ℓ` are independent (`LinkFrame.iSupIndep_closedWeight`): if `y ∈ k(Z)_ℓ` lies in the sum of the `k(Z)_m` with `m ≠ ℓ`, then `y ρ(b') = ρ(a')` with `σ(b') ∈ K_N` and `σ(a')` in the sum of the `K_μ` with `μ ≠ ℓ + N`. With `y ρ(b) = ρ(a)` as above, `a b' - a' b` lies in `P`, and `P` is graded, so `a b' ∈ P` and `y = 0`. Every section of `U` is a sum of homogeneous sections, so its image lies in the sum of the `k(Z)_ℓ`, and `k(Z)` is the fraction field of the image of `Γ(U)`. So Lemma 11.1.2(4) applies to `k(Z)` (`IsWeightFamily.trdeg_eq`): `dim Z = trdeg_k k(Z) = n(Z) + j(Z)`. If `Z ≠ X`, then `dim Z < dim X = n(A) + j(A)`.

## Main definitions

* `Singularity.LinkFrame.closedWeight`: the weight subgroups `k(Z)_ℓ`.
* `Singularity.LinkFrame.closedInvariantField`: the field `k(Z)^T`.
* `Singularity.LinkFrame.closedN`, `Singularity.LinkFrame.closedJ`: `n(Z)` and `j(Z)`.

## Main results

* `Singularity.LinkFrame.isWeightFamily_closedWeight`: the `k(Z)_ℓ` form a weight family.
* `Singularity.LinkFrame.closedJ_le`: `j(Z) ≤ j(A)` (Proposition 11.2.3(2)).
* `Singularity.LinkFrame.closedN_le`: `n(Z) ≤ n(A)` (Proposition 11.2.3(2)).
* `Singularity.LinkFrame.iSupIndep_closedWeight`: if `Z` is torus stable, the `k(Z)_ℓ` are independent.
* `Singularity.LinkFrame.topologicalKrullDim_subscheme_eq`: if `Z` is torus stable, `dim Z = n(Z) + j(Z)` (Proposition 11.2.3(2)).
* `Singularity.LinkFrame.closedN_add_closedJ_lt`: if `Z` is torus stable and `Z ≠ X`, then `n(Z) + j(Z) < n(A) + j(A)` (Proposition 11.2.3(2)).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (I : A.X.IdealSheafData)
  [IsIntegral I.subscheme]

/-- The image `ξ` in `X` of the generic point of the closed subscheme `Z` of `I`. -/
noncomputable abbrev closedPoint : A.X :=
  I.subschemeι (genericPoint I.subscheme)

/-- The map `σ : Γ(U_ξ) → K(X)` from the sections on the torus stable affine open set `U_ξ` of the frame. -/
noncomputable abbrev closedSections :
    Γ(A.X, A.stableOpen (A.closedPoint I)) →+* A.X.functionField :=
  sectionsToFunctionField _ (A.closedPoint I) (A.mem_stableOpen _)

/-- The map `ρ : Γ(U_ξ) → k(Z)` through the stalk `𝒪_{X,ξ}`. -/
noncomputable abbrev closedRestrict :
    Γ(A.X, A.stableOpen (A.closedPoint I)) →+* I.subscheme.functionField :=
  (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom.comp
    (A.X.presheaf.germ (A.stableOpen (A.closedPoint I) : A.X.Opens) (A.closedPoint I)
      (A.mem_stableOpen _)).hom

/-- The map `σ : Γ(U_ξ) → K(X)` is injective. -/
theorem closedSections_injective : Function.Injective (A.closedSections I) :=
  (IsFractionRing.injective (A.X.presheaf.stalk (A.closedPoint I)) A.X.functionField).comp
    (germ_injective_of_isIntegral _ _ _)

/-- A section `a` of `U_ξ` has `ρ(a) = 0` if and only if it lies in the ideal of `Z ∩ U_ξ`. -/
theorem closedRestrict_eq_zero_iff {a : Γ(A.X, A.stableOpen (A.closedPoint I))} :
    A.closedRestrict I a = 0 ↔ a ∈ I.ideal (A.stableOpen (A.closedPoint I)) := by
  have h := Scheme.Hom.germ_stalkMap_apply I.subschemeι
    (A.stableOpen (A.closedPoint I) : A.X.Opens) (genericPoint I.subscheme) (A.mem_stableOpen _) a
  change (I.subschemeι.stalkMap _) (A.X.presheaf.germ _ _ _ a) = 0 ↔ _
  rw [h, ← I.ker_subschemeι_app, RingHom.mem_ker]
  exact (injective_iff_map_eq_zero' _).1 (germ_injective_of_isIntegral _ _ _) _

/-- If `ρ(a) ≠ 0`, then `σ(a) ≠ 0`. -/
theorem closedSections_ne_zero {a : Γ(A.X, A.stableOpen (A.closedPoint I))}
    (ha : A.closedRestrict I a ≠ 0) : A.closedSections I a ≠ 0 := fun h =>
  ha (by rw [A.closedSections_injective I (h.trans (map_zero _).symm), map_zero])

/-- The weight subgroup `k(Z)_ℓ`: the elements `y` with `y ρ(b) = ρ(a)` for sections `a`, `b` of `U_ξ` with `σ(a) ∈ K_{ℓ+ν}`, `σ(b) ∈ K_ν` and `ρ(b) ≠ 0`. -/
def closedWeight (ℓ : Fin A.rank → ℤ) : AddSubgroup I.subscheme.functionField where
  carrier := {y | ∃ ν, ∃ a b, A.closedSections I a ∈ A.weight (ℓ + ν) ∧
    A.closedSections I b ∈ A.weight ν ∧ A.closedRestrict I b ≠ 0 ∧
    y * A.closedRestrict I b = A.closedRestrict I a}
  zero_mem' := ⟨0, 0, 1, by rw [map_zero]; exact zero_mem _,
    by rw [map_one]; exact A.one_mem_weight, by rw [map_one]; exact one_ne_zero,
    by rw [zero_mul, map_zero]⟩
  add_mem' := by
    rintro y y' ⟨ν, a, b, ha, hb, hb0, hy⟩ ⟨ν', a', b', ha', hb', hb0', hy'⟩
    refine ⟨ν + ν', a * b' + a' * b, b * b', ?_, ?_, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul]
      refine add_mem ?_ ?_
      · rw [← add_assoc]
        exact A.isWeightFamily.mul_mem ha hb'
      · rw [show ℓ + (ν + ν') = ℓ + ν' + ν by abel]
        exact A.isWeightFamily.mul_mem ha' hb
    · rw [map_mul]
      exact A.isWeightFamily.mul_mem hb hb'
    · rw [map_mul]
      exact mul_ne_zero hb0 hb0'
    · rw [map_add, map_mul, map_mul, map_mul, ← hy, ← hy']
      ring
  neg_mem' := by
    rintro y ⟨ν, a, b, ha, hb, hb0, hy⟩
    exact ⟨ν, -a, b, by rw [map_neg]; exact neg_mem ha, hb, hb0, by rw [neg_mul, hy, map_neg]⟩

/-- The `k(Z)_ℓ` form a weight family. -/
theorem isWeightFamily_closedWeight : IsWeightFamily (A.closedWeight I) where
  mul_mem := by
    rintro ℓ m y y' ⟨ν, a, b, ha, hb, hb0, hy⟩ ⟨ν', a', b', ha', hb', hb0', hy'⟩
    refine ⟨ν + ν', a * a', b * b', ?_, ?_, ?_, ?_⟩
    · rw [map_mul, show ℓ + m + (ν + ν') = ℓ + ν + (m + ν') by abel]
      exact A.isWeightFamily.mul_mem ha ha'
    · rw [map_mul]
      exact A.isWeightFamily.mul_mem hb hb'
    · rw [map_mul]
      exact mul_ne_zero hb0 hb0'
    · rw [map_mul, map_mul, ← hy, ← hy']
      ring
  inv_mem := by
    rintro ℓ y ⟨ν, a, b, ha, hb, hb0, hy⟩
    by_cases hy0 : y = 0
    · rw [hy0, inv_zero]
      exact zero_mem _
    have ha0 : A.closedRestrict I a ≠ 0 := by
      rw [← hy]
      exact mul_ne_zero hy0 hb0
    refine ⟨ℓ + ν, b, a, ?_, ha, ha0, ?_⟩
    · rwa [neg_add_cancel_left]
    · rw [← hy, inv_mul_cancel_left₀ hy0]
  one_mem := ⟨0, 1, 1, by rw [map_one, add_zero]; exact A.one_mem_weight,
    by rw [map_one]; exact A.one_mem_weight, by rw [map_one]; exact one_ne_zero,
    by rw [one_mul]⟩

/-- The image in `k(Z)` of an element of `k` under `𝒪_{X,ξ} → k(Z)` is its image under the structure map of `Z`. -/
theorem stalkMap_toStalk (c : k) :
    (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom (A.toStalk (A.closedPoint I) c) =
      toFunctionField (I.subschemeι ≫ A.toBase) c := by
  have hZ : toFunctionField (I.subschemeι ≫ A.toBase) c =
      I.subscheme.presheaf.germ ⊤ (genericPoint I.subscheme) trivial
        (I.subschemeι.appTop (A.toBase.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) := by
    show ((Scheme.ΓSpecIso (.of k)).inv ≫ (I.subschemeι ≫ A.toBase).appTop ≫
      I.subscheme.presheaf.germ ⊤ _ trivial).hom c = _
    rw [Scheme.Hom.comp_appTop]
    rfl
  exact (Scheme.Hom.germ_stalkMap_apply I.subschemeι ⊤ _ trivial
    (A.toBase.appTop ((Scheme.ΓSpecIso (.of k)).inv c))).trans hZ.symm

/-- The image of `k` in `k(Z)` lies in `k(Z)_0`. -/
theorem toFunctionField_mem_closedWeight (c : k) :
    toFunctionField (I.subschemeι ≫ A.toBase) c ∈ A.closedWeight I 0 := by
  let a : Γ(A.X, A.stableOpen (A.closedPoint I)) :=
    A.X.presheaf.map (homOfLE (le_top : (A.stableOpen (A.closedPoint I) : A.X.Opens) ≤ ⊤)).op
      (A.toBase.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  have hga : A.X.presheaf.germ _ (A.closedPoint I) (A.mem_stableOpen _) a =
      A.toStalk (A.closedPoint I) c :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  refine ⟨0, a, 1, ?_, ?_, ?_, ?_⟩
  · rw [add_zero]
    show algebraMap _ A.X.functionField (A.X.presheaf.germ _ _ (A.mem_stableOpen _) a) ∈ _
    rw [hga, ← RingHom.comp_apply, A.algebraMap_comp_toStalk]
    exact A.base_mem_weight c
  · rw [map_one]
    exact A.one_mem_weight
  · rw [map_one]
    exact one_ne_zero
  · rw [map_one, mul_one]
    show _ = (I.subschemeι.stalkMap _).hom (A.X.presheaf.germ _ _ (A.mem_stableOpen _) a)
    rw [hga, A.stalkMap_toStalk]

/-- The field `k(Z)^T = k(Z)_0` of invariant rational functions on `Z`. -/
noncomputable def closedInvariantField : Subfield I.subscheme.functionField :=
  (A.isWeightFamily_closedWeight I).invariantField

/-- The field `k(Z)^T` is an extension of `k`. -/
noncomputable instance : Algebra k (A.closedInvariantField I) :=
  ((toFunctionField (I.subschemeι ≫ A.toBase)).codRestrict (A.closedInvariantField I)
    (A.toFunctionField_mem_closedWeight I)).toAlgebra

/-- The effective dimension `n(Z) = trdeg_k k(Z)^T`. -/
noncomputable def closedN : ℕ :=
  (Algebra.trdeg k (A.closedInvariantField I)).toNat

/-- The torus rank `j(Z)`: the rank of the subgroup of `ℤ^r` generated by the weights `ℓ` with `k(Z)_ℓ ≠ 0`. -/
noncomputable def closedJ : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {ℓ : Fin A.rank → ℤ | A.closedWeight I ℓ ≠ ⊥})

/-- Every weight of `Z` is a weight of `X`: a nonzero element of `k(Z)_ℓ` is a quotient of images of sections whose images in `K` are nonzero elements of `K_{ℓ+ν}` and `K_ν`. -/
theorem closedWeight_ne_bot {ℓ : Fin A.rank → ℤ} (h : A.closedWeight I ℓ ≠ ⊥) :
    A.weight ℓ ≠ ⊥ := by
  obtain ⟨y, ⟨ν, a, b, ha, hb, hb0, hy⟩, hy0⟩ := IsWeightFamily.ne_bot_iff.1 h
  have ha0 : A.closedRestrict I a ≠ 0 := by
    rw [← hy]
    exact mul_ne_zero hy0 hb0
  have h := A.weightLattice.sub_mem
    (A.weight_ne_bot_iff.2 ⟨_, ha, A.closedSections_ne_zero I ha0⟩)
    (A.weight_ne_bot_iff.2 ⟨_, hb, A.closedSections_ne_zero I hb0⟩)
  rwa [add_sub_cancel_right] at h

/-- Proposition 11.2.3(2): `j(Z) ≤ j(A)`. The weights of `Z` are weights of `X` (`LinkFrame.closedWeight_ne_bot`). -/
theorem closedJ_le : A.closedJ I ≤ A.j :=
  Submodule.finrank_mono (Submodule.span_mono fun _ => A.closedWeight_ne_bot I)

/-- `trdeg_k k(Z)^T ≤ trdeg_k K^T`. An element of `k(Z)^T` is `ρ(a) / ρ(b)` with `σ(a), σ(b) ∈ K_ν`. The germ of `b` at `ξ` is a unit, since its image in `k(Z)` is not zero, so the element is the image of the germ `a / b`, whose image in `K` lies in `K^T`. So `k(Z)^T` lies in the image of a `k`-subalgebra of `K^T`. -/
theorem trdeg_closedInvariantField_le :
    Algebra.trdeg k (A.closedInvariantField I) ≤ Algebra.trdeg k A.invariantField := by
  let ξ := A.closedPoint I
  let iR : A.X.presheaf.stalk ξ →+* A.X.functionField := algebraMap _ _
  let ψ : A.X.presheaf.stalk ξ →+* I.subscheme.functionField :=
    (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom
  have hiR : Function.Injective iR := IsFractionRing.injective _ _
  let _ : Algebra k I.subscheme.functionField :=
    (toFunctionField (I.subschemeι ≫ A.toBase)).toAlgebra
  -- The `k`-subalgebra `𝒪_{X,ξ} ∩ K^T` of `K^T` and its map to `k(Z)`.
  let E₁ : Subalgebra k A.invariantField :=
    { carrier := {x | (x : A.X.functionField) ∈ iR.range}
      mul_mem' := fun hx hy => iR.range.mul_mem hx hy
      one_mem' := iR.range.one_mem
      add_mem' := fun hx hy => iR.range.add_mem hx hy
      zero_mem' := iR.range.zero_mem
      algebraMap_mem' := fun c =>
        ⟨A.toStalk ξ c, RingHom.congr_fun (A.algebraMap_comp_toStalk ξ) c⟩ }
  let e := RingEquiv.ofBijective iR.rangeRestrict
    ⟨fun a b h => hiR (congrArg Subtype.val h), iR.rangeRestrict_surjective⟩
  let ρ0 : E₁ →+* I.subscheme.functionField := ψ.comp (e.symm.toRingHom.comp
    { toFun := fun x => ⟨((x : A.invariantField) : A.X.functionField), x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
  have hρ0 : ∀ g (x : E₁), ((x : A.invariantField) : A.X.functionField) = iR g → ρ0 x = ψ g := by
    intro g x hx
    show ψ (e.symm _) = ψ g
    congr 1
    exact e.symm_apply_eq.2 (Subtype.ext hx)
  let ρ : E₁ →ₐ[k] I.subscheme.functionField :=
    { ρ0 with
      commutes' := fun c => (hρ0 (A.toStalk ξ c) _
        (RingHom.congr_fun (A.algebraMap_comp_toStalk ξ) c).symm).trans (A.stalkMap_toStalk I c) }
  -- Every element of `k(Z)^T` is in the image of `ρ`.
  have hsurj : ∀ y ∈ A.closedWeight I 0, ∃ x, ρ x = y := by
    rintro y ⟨ν, a, b, ha, hb, hb0, hy⟩
    have hu : IsUnit (A.X.presheaf.germ _ ξ (A.mem_stableOpen ξ) b) :=
      isUnit_of_map_unit (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom _ (Ne.isUnit hb0)
    let g := A.X.presheaf.germ _ ξ (A.mem_stableOpen ξ) a * ↑hu.unit⁻¹
    have hgb : g * A.X.presheaf.germ _ ξ (A.mem_stableOpen ξ) b =
        A.X.presheaf.germ _ ξ (A.mem_stableOpen ξ) a := by
      rw [mul_assoc, hu.val_inv_mul, mul_one]
    have hσ : iR g * A.closedSections I b = A.closedSections I a :=
      (map_mul iR _ _).symm.trans (congrArg iR hgb)
    have hg : iR g ∈ A.weight 0 := by
      rw [eq_div_of_mul_eq (A.closedSections_ne_zero I hb0) hσ, div_eq_mul_inv, ← add_neg_cancel ν]
      exact A.isWeightFamily.mul_mem (by rwa [zero_add] at ha) (A.isWeightFamily.inv_mem hb)
    refine ⟨⟨⟨iR g, hg⟩, g, rfl⟩, ?_⟩
    show ρ0 _ = y
    rw [hρ0 g _ rfl]
    refine mul_right_cancel₀ hb0 ?_
    rw [hy]
    exact (map_mul ψ _ _).symm.trans (congrArg ψ hgb)
  let φ : A.closedInvariantField I →ₐ[k] ρ.range :=
    { toFun := fun y => ⟨y, hsurj y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  calc Algebra.trdeg k (A.closedInvariantField I) ≤ Algebra.trdeg k ρ.range :=
        trdeg_le_of_injective φ fun _ _ h => Subtype.ext (Subtype.ext_iff.1 h :)
    _ ≤ Algebra.trdeg k E₁ := trdeg_le_of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
    _ ≤ Algebra.trdeg k A.invariantField := trdeg_le_of_injective E₁.val Subtype.val_injective

/-- Proposition 11.2.3(2): `n(Z) ≤ n(A)` (`LinkFrame.trdeg_closedInvariantField_le`). -/
theorem closedN_le : A.closedN I ≤ A.n :=
  Cardinal.toNat_le_toNat (A.trdeg_closedInvariantField_le I)
    (by rw [A.trdeg_invariantField]; exact Cardinal.natCast_lt_aleph0)

/-- If `Z` is torus stable, the `k(Z)_ℓ` are independent. Let `y ∈ k(Z)_ℓ`, with `y ρ(b) = ρ(a)`, lie in the sum of the `k(Z)_m` with `m ≠ ℓ`. Then `y ρ(b') = ρ(a')` with `σ(b') ∈ K_N` and `σ(a')` in the sum of the `K_μ` with `μ ≠ ℓ + N`. The section `a b' - a' b` lies in the ideal `P` of `Z ∩ U_ξ`, and `σ(a b') ∈ K_{ℓ+ν+N}` while `σ(a' b)` has no component of that weight. Since `P` is graded, `a b' ∈ P`, so `ρ(a) ρ(b') = 0` and `y = 0`. -/
theorem iSupIndep_closedWeight (hI : A.IsInvariant I) : iSupIndep (A.closedWeight I) := by
  intro ℓ
  rw [AddSubgroup.disjoint_def]
  intro y hy hz
  let P : I.subscheme.functionField → Prop := fun z => ∃ N a' b',
    A.closedSections I a' ∈ ⨆ (μ) (_ : μ ≠ ℓ + N), A.weight μ ∧
      A.closedSections I b' ∈ A.weight N ∧ A.closedRestrict I b' ≠ 0 ∧
        z * A.closedRestrict I b' = A.closedRestrict I a'
  have h0 : P 0 := ⟨0, 0, 1, by rw [map_zero]; exact zero_mem _,
    by rw [map_one]; exact A.one_mem_weight, by rw [map_one]; exact one_ne_zero,
    by rw [zero_mul, map_zero]⟩
  have key : P y := AddSubgroup.iSup_induction (C := P) _ hz
    (fun m z hz => by
      by_cases hm : m = ℓ
      · rw [iSup_neg (not_not.2 hm), AddSubgroup.mem_bot] at hz
        rw [hz]
        exact h0
      · rw [iSup_pos hm] at hz
        obtain ⟨ν, a, b, ha, hb, hb0, hz⟩ := hz
        exact ⟨ν, a, b, AddSubgroup.mem_iSup_of_mem (m + ν) (AddSubgroup.mem_iSup_of_mem
          (fun h => hm (add_right_cancel h)) ha), hb, hb0, hz⟩)
    h0
    (fun z z' ⟨N, a, b, ha, hb, hb0, hz⟩ ⟨N', a', b', ha', hb', hb0', hz'⟩ => by
      refine ⟨N + N', a * b' + a' * b, b * b', ?_, ?_, ?_, ?_⟩
      · rw [map_add, map_mul, map_mul]
        refine add_mem ?_ ?_
        · rw [← add_assoc]
          exact A.isWeightFamily.mul_mem_iSup_ne ha hb'
        · rw [show ℓ + (N + N') = ℓ + N' + N by abel]
          exact A.isWeightFamily.mul_mem_iSup_ne ha' hb
      · rw [map_mul]
        exact A.isWeightFamily.mul_mem hb hb'
      · rw [map_mul]
        exact mul_ne_zero hb0 hb0'
      · rw [map_add, map_mul, map_mul, map_mul, ← hz, ← hz']
        ring)
  obtain ⟨ν, a, b, ha, hb, hb0, hya⟩ := hy
  obtain ⟨N, a', b', ha', hb', hb0', hya'⟩ := key
  have hu : A.closedSections I (a * b') ∈ A.weight (ℓ + ν + N) := by
    rw [map_mul]
    exact A.isWeightFamily.mul_mem ha hb'
  have hv : A.closedSections I (a' * b) ∈ ⨆ (μ) (_ : μ ≠ ℓ + ν + N), A.weight μ := by
    rw [map_mul, add_right_comm]
    exact A.isWeightFamily.mul_mem_iSup_ne ha' hb
  have hP : a * b' - a' * b ∈ I.ideal (A.stableOpen (A.closedPoint I)) := by
    rw [← A.closedRestrict_eq_zero_iff I, map_sub, map_mul, map_mul, ← hya, ← hya']
    ring
  obtain ⟨w, hw, hwu⟩ := AddSubgroup.mem_map.1 (IsWeightFamily.mem_of_isGradedBy A.independent
    (hI (A.closedPoint I)) hu hv (AddSubgroup.mem_map.2 ⟨_, hP, map_sub _ _ _⟩))
  rw [A.closedSections_injective I hwu] at hw
  have hab := (A.closedRestrict_eq_zero_iff I).2 hw
  rw [map_mul, ← hya] at hab
  exact (mul_eq_zero.1 ((mul_eq_zero.1 hab).resolve_right hb0')).resolve_right hb0

/-- The image `ρ(a)` of a section of `U_ξ` lies in the sum of the `k(Z)_ℓ`: the section is a sum of homogeneous sections. -/
theorem closedRestrict_mem_iSup (a : Γ(A.X, A.stableOpen (A.closedPoint I))) :
    A.closedRestrict I a ∈ ⨆ ℓ, A.closedWeight I ℓ := by
  have ha : A.closedSections I a ∈ (A.closedSections I).range.toAddSubgroup := ⟨a, rfl⟩
  rw [A.graded (A.closedPoint I)] at ha
  obtain ⟨a', ha', h⟩ : ∃ a', A.closedSections I a' = A.closedSections I a ∧
      A.closedRestrict I a' ∈ ⨆ ℓ, A.closedWeight I ℓ :=
    AddSubgroup.iSup_induction (C := fun x => ∃ a', A.closedSections I a' = x ∧
      A.closedRestrict I a' ∈ ⨆ ℓ, A.closedWeight I ℓ) _ ha
      (fun ℓ x hx => by
        obtain ⟨⟨a', rfl⟩, hx⟩ := AddSubgroup.mem_inf.1 hx
        exact ⟨a', rfl, AddSubgroup.mem_iSup_of_mem ℓ ⟨0, a', 1, by rwa [add_zero],
          by rw [map_one]; exact A.one_mem_weight, by rw [map_one]; exact one_ne_zero,
          by rw [map_one, mul_one]⟩⟩)
      ⟨0, map_zero _, by rw [map_zero]; exact zero_mem _⟩
      (fun _ _ ⟨a₁, h₁, h₁'⟩ ⟨a₂, h₂, h₂'⟩ =>
        ⟨a₁ + a₂, by rw [map_add, h₁, h₂], by rw [map_add]; exact add_mem h₁' h₂'⟩)
  rwa [← A.closedSections_injective I ha']

/-- Every `y ∈ k(Z)` has `y s` in the sum of the `k(Z)_ℓ` for a nonzero `s` in that sum: `k(Z)` is the fraction field of the image of `Γ(U_ξ)`. -/
theorem exists_mul_mem_iSup_closedWeight (y : I.subscheme.functionField) :
    ∃ s ∈ ⨆ ℓ, A.closedWeight I ℓ, s ≠ 0 ∧ y * s ∈ ⨆ ℓ, A.closedWeight I ℓ := by
  let ξ := A.closedPoint I
  let ψ : A.X.presheaf.stalk ξ →+* I.subscheme.functionField :=
    (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom
  have hξ : ξ ∈ (A.stableOpen ξ : A.X.Opens) := A.mem_stableOpen ξ
  let _ : Algebra Γ(A.X, A.stableOpen ξ) (A.X.presheaf.stalk ξ) :=
    TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨ξ, hξ⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk ξ)
      ((A.stableOpen ξ).2.primeIdealOf ⟨ξ, hξ⟩).asIdeal :=
    (A.stableOpen ξ).2.isLocalization_stalk ⟨ξ, hξ⟩
  obtain ⟨r, rfl⟩ := I.subschemeι.stalkMap_surjective (genericPoint I.subscheme) y
  obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((A.stableOpen ξ).2.primeIdealOf ⟨ξ, hξ⟩).asIdeal.primeCompl r
  have h : ψ (IsLocalization.mk' _ a d) * A.closedRestrict I d = A.closedRestrict I a :=
    (map_mul ψ _ _).symm.trans (congrArg ψ (IsLocalization.mk'_spec _ a d))
  have ha := A.closedRestrict_mem_iSup I a
  rw [← h] at ha
  exact ⟨_, A.closedRestrict_mem_iSup I d,
    ((IsLocalization.map_units (A.X.presheaf.stalk ξ) d).map ψ).ne_zero, ha⟩

/-- If `Z` is torus stable, `trdeg_k k(Z) = n(Z) + j(Z)` (Lemma 11.1.2(4) for `k(Z)`, `IsWeightFamily.trdeg_eq`). -/
theorem trdeg_eq_closedN_add_closedJ (hI : A.IsInvariant I) :
    letI := (toFunctionField (I.subschemeι ≫ A.toBase)).toAlgebra
    Algebra.trdeg k I.subscheme.functionField = A.closedN I + A.closedJ I := by
  let _ := (toFunctionField (I.subschemeι ≫ A.toBase)).toAlgebra
  have : IsScalarTower k (A.closedInvariantField I) I.subscheme.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hlt : Algebra.trdeg k (A.closedInvariantField I) < Cardinal.aleph0 :=
    (A.trdeg_closedInvariantField_le I).trans_lt
      (by rw [A.trdeg_invariantField]; exact Cardinal.natCast_lt_aleph0)
  rw [closedN, Cardinal.cast_toNat_of_lt_aleph0 hlt]
  exact (A.isWeightFamily_closedWeight I).trdeg_eq (A.iSupIndep_closedWeight I hI)
    (F := A.closedInvariantField I) (fun _ => Iff.rfl) (A.exists_mul_mem_iSup_closedWeight I)

/-- Proposition 11.2.3(2): if `Z` is torus stable, `dim Z = n(Z) + j(Z)`. It is `trdeg_k k(Z)` (`topologicalKrullDim_eq_toENat_trdeg`). -/
theorem topologicalKrullDim_subscheme_eq (hI : A.IsInvariant I) :
    topologicalKrullDim I.subscheme = (((A.closedN I + A.closedJ I : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hdim : topologicalKrullDim I.subscheme =
      ((@Algebra.trdeg k I.subscheme.functionField _ _
        (toFunctionField (I.subschemeι ≫ A.toBase)).toAlgebra).toENat : WithBot ℕ∞) :=
    topologicalKrullDim_eq_toENat_trdeg (I.subschemeι ≫ A.toBase)
  rw [hdim, A.trdeg_eq_closedN_add_closedJ I hI, ← Nat.cast_add, Cardinal.toENat_nat]

/-- Proposition 11.2.3(2): if `Z` is torus stable and `Z ≠ X`, then `n(Z) + j(Z) < n(A) + j(A)`. Both sides are dimensions, and the proper closed subset `Z` of the irreducible `X` has smaller dimension. -/
theorem closedN_add_closedJ_lt (hI : A.IsInvariant I) (hne : (I.support : Set A.X) ≠ Set.univ) :
    A.closedN I + A.closedJ I < A.n + A.j := by
  have h := topologicalKrullDim_add_one_le_of_isClosedEmbedding I.subschemeι.isClosedEmbedding
    (by rw [I.range_subschemeι]; exact hne)
  rw [A.topologicalKrullDim_subscheme_eq I hI, A.topologicalKrullDim_eq, ← WithBot.coe_one,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at h
  omega

end LinkFrame

end Singularity
