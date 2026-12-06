/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G8Patching.ProjectiveStep
import Singularity.Scheme.Reduction
import Singularity.Scheme.Dimension
import Singularity.Scheme.RegularLocus
import Singularity.Alteration.Basic
import Singularity.Valuation.T8ProjSchemeModel

/-!
# Theorem 7.1 of note 45: H gives Res

This file is part of issue G8-21 (#1323) of milestone "G8. Patching". It proves Theorem 7.1 of note 45 (`resolution_of_projectiveResolution`): for each field `k` and each `n`, `H_n(K)` gives `Res_n(K)`. The proof uses one standard fact of scheme theory that Mathlib and the repository do not have. It is the named proposition `ExtensionOfModification`, with references: a modification of an open subset `A` of an integral variety `Z` that is an isomorphism over a regular open set `P` extends to a modification of `Z` that is an isomorphism over `P`. The proof in the literature uses the blowup form of projective birational morphisms (F1), the gluing of ideals (F3) and the extension of coherent ideals. Mathlib has no blowups of schemes.

* Target: G8 (node G8.11 of note 45, Section 10).
* Status: Theorem 7.1 is proved in Lean from `ExtensionOfModification`. That fact is cited and not proved in Lean.
* Source: note 45, Theorem 7.1; referee report 45a; tracking issue #1239.

## The proof

Step 1 (note 45, Theorem 7.1, Step 1). A variety is the union of its irreducible components. `Singularity.Reduction.resolution_of_integralResolution` reduces the problem to integral varieties.

Step 2. Let `X` be an integral variety over `k` of dimension at most `n`. Choose a finite cover of `X` by affine open sets `V_1, ..., V_r`. By induction on a finite set `T` of affine open sets of `X`, there is a morphism `π : Z ⟶ X` with these properties (`StepInvariant`):

1. `Z` is integral and `π` is proper.
2. `π` is an isomorphism over the regular locus of `X`.
3. For each nonempty affine open set `W` of `X`, the open set `π⁻¹(W)` is quasi-projective over `k`.
4. For each `W` in `T`, the open set `π⁻¹(W)` is regular.

For `T = ∅`, take `π = 𝟙 X`. An integral affine scheme of finite type over `k` is quasi-projective over `k` (`isQuasiProjectiveOver_of_isAffine`, proved in Lean). For the step from `T` to `T ∪ {W}`, let `A = π⁻¹(W)`. If `A` is empty, keep `π`. Otherwise `A` is an integral variety of dimension at most `n` that is quasi-projective over `k`. `H_n(K)` gives a resolution `ρ : A' ⟶ A` with `A'` quasi-projective over `k`. Let `P` be the regular locus of `Z`. The resolution `ρ` is an isomorphism over `A ∩ P`. `ExtensionOfModification` gives `ρ' : Z' ⟶ Z` that is `ρ` over `A` and an isomorphism over `P`. Then `ρ' ≫ π` has the properties for `T ∪ {W}`.

When `T` covers `X`, the scheme `Z` is regular, and `π` is a resolution: the preimage of the regular locus of `X` is a nonempty open subset of the irreducible space `Z`, so it is dense.

## Main definitions

* `ExtensionOfModification`: the standard fact (cited).
* `StepInvariant X f T`: the invariant of the induction in Step 2.

## Main results

* `isQuasiProjectiveOver_of_isAffine`: an integral affine scheme of finite type over `k` is quasi-projective over `k`.
* `resolution_of_integral_of_projectiveResolution`: Step 2.
* `resolutionInDimOver_of_projectiveResolutionInDimOver`: `H_n(K)` gives `Res_n(K)`.
* `resolution_of_projectiveResolution_of_standard`: Theorem 7.1 of note 45 from `ExtensionOfModification`.
* `resolutionInDim_of_projectiveResolutionInDim_of_standard`, `patchInDim_of_patchStepProj_standard`, `patchInDim_of_patchStepProj_inputs_standard`, `patchInDim_le_three_standard`, `g8_of_patchStepProj_standard`: the results of `Singularity.General.G8Patching.ProjectiveStep` that take Theorem 7.1 as a hypothesis, with `ExtensionOfModification` in its place.

## References

* [Har77] R. Hartshorne, *Algebraic geometry*, GTM 52, Springer (1977), Theorem II.7.17, Proposition II.6.11, Exercise II.5.15.
* [Liu02] Q. Liu, *Algebraic geometry and arithmetic curves*, Oxford (2002), Theorem 8.1.24.
* [Stacks] The Stacks project authors, *The Stacks project*, Tags 01PF, 01VZ, 02ND, 02NS, 0805, 0807, 07RL, 087S, 0BCL, 0C4M, 0C4N, 0C4P.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity.General.G8Patching

open Reduction T0Statements

/-! ### The standard fact -/

/-- **The extension of a modification over a regular open set** (note 45, Theorem 7.1, Step 2, one step of the induction). Let `Z` be an integral variety over `k`, with structure morphism `g`. Let `A` and `P` be open subsets of `Z`, with `P` regular and nonempty and `A` quasi-projective over `k`. Let `ρ : A' ⟶ A` be a proper morphism, with `A'` integral and quasi-projective over `k`, that is an isomorphism over `A ∩ P`. Then there is a proper morphism `ρ' : Z' ⟶ Z`, with `Z'` integral, such that:

1. `ρ'` is an isomorphism over `P`;
2. over `A`, the morphism `ρ'` is `ρ`: there is an isomorphism `e : A' ≅ ρ'⁻¹(A)` with `e ≫ ρ' = ρ`;
3. for each open subset `W` of `Z` that is quasi-projective over `k`, the open subset `ρ'⁻¹(W)` of `Z'` is quasi-projective over `k`.

Proof in the literature (note 45, Theorem 7.1, Step 2). The morphism `ρ` is quasi-projective [Stacks, Tag 0C4N] and proper, so it is projective [Stacks, Tag 0BCL]. It is birational, because `A ∩ P` is a nonempty open subset of the integral scheme `A`. A projective birational morphism onto a quasi-projective integral scheme over a field is the blowup of a coherent ideal `J ≠ 0` (F1: [Har77, Theorem II.7.17], [Liu02, Theorem 8.1.24]). The ideal `J 𝒪_{A'}` is invertible, so `J` is invertible on `A ∩ P` (F2). The scheme `P` is regular, so it is locally factorial. Thus the closure in `P` of the effective Cartier divisor of `J` on `A ∩ P` is an effective Cartier divisor on `P` [Har77, Proposition II.6.11]. Its ideal agrees with `J` on `A ∩ P`, so the two ideals glue to a coherent ideal on `A ∪ P` (F3). A coherent ideal on an open subset of a Noetherian scheme extends to a coherent ideal `J'` on `Z` [Stacks, Tag 01PF], [Har77, Exercise II.5.15]. Let `ρ' : Z' ⟶ Z` be the blowup of `J'`. The blowup commutes with restriction to open sets [Stacks, Tag 0805]: it is `ρ` over `A`, and it is an isomorphism over `P`, where `J'` is invertible [Stacks, Tag 0807]. The scheme `Z'` is integral [Stacks, Tag 02ND], and `ρ'` is projective [Stacks, Tag 02NS], so it is proper. Over an open set `W` that is quasi-projective over `k`, the blowup `ρ'⁻¹(W) ⟶ W` is projective, and a composite of quasi-projective morphisms over the affine scheme `Spec k` is quasi-projective [Stacks, Tags 07RL and 0C4M], so it has an immersion into a projective space over `k` [Stacks, Tag 01VZ]; see also [Stacks, Tags 0C4P and 087S] (referee report 45a). Status: cited. Mathlib has no blowups of schemes. This is a definition of a proposition, not an axiom. -/
def ExtensionOfModification : Prop :=
  ∀ (k : Type u) [Field k] (Z : Scheme.{u}) (g : Z ⟶ Spec (.of k)) [IsVariety Z g],
    IsIntegral Z → ∀ (A P : Z.Opens), (P : Set Z) ⊆ regularLocus Z → (P : Set Z).Nonempty →
    IsQuasiProjectiveOver k A (A.ι ≫ g) →
    ∀ (A' : Scheme.{u}) (ρ : A' ⟶ A), IsIntegral A' → IsProper ρ →
      IsQuasiProjectiveOver k A' (ρ ≫ A.ι ≫ g) → IsIso (ρ ∣_ (A.ι ⁻¹ᵁ P)) →
      ∃ (Z' : Scheme.{u}) (ρ' : Z' ⟶ Z), IsIntegral Z' ∧ IsProper ρ' ∧ IsIso (ρ' ∣_ P) ∧
        (∃ e : A' ≅ (ρ' ⁻¹ᵁ A).toScheme, e.hom ≫ (ρ' ∣_ A) = ρ) ∧
        ∀ W : Z.Opens, IsQuasiProjectiveOver k W (W.ι ≫ g) →
          IsQuasiProjectiveOver k (ρ' ⁻¹ᵁ W) ((ρ' ⁻¹ᵁ W).ι ≫ ρ' ≫ g)

/-! ### An integral affine variety is quasi-projective -/

section Affine

open T8Compactness T8Completion T8ModelScheme T8ProjSchemeModel

variable {k : Type u} [Field k]

/-- The `k`-subalgebra `k[x/1 : x ∈ T]` of `K`, for `T = {1} ∪ S`, is the subalgebra generated by `S`. -/
lemma projectiveChart_one {K : Type u} [Field K] [Algebra k K] (T : Finset K) (S : Set K)
    (hT : (T : Set K) = insert 1 S) :
    projectiveChart k T 1 = Algebra.adjoin k S := by
  rw [projectiveChart]
  simp only [div_one, Set.image_id']
  rw [hT]
  refine le_antisymm (Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨one_mem _,
    Algebra.subset_adjoin⟩)) (Algebra.adjoin_mono (Set.subset_insert _ _))

set_option backward.isDefEq.respectTransparency false in
/-- **An integral affine scheme of finite type over a field is quasi-projective.** Let `X` be an integral affine scheme and `f : X ⟶ Spec k` a morphism locally of finite type. Then `X` is quasi-projective over `k`. The ring `R = Γ(X)` is a domain of finite type over `k`. Let `s` be a finite set of generators and `K` the fraction field of `R`. With `T = {1} ∪ s ⊆ K`, the chart `k[x/1 : x ∈ T]` of the projective closure `projModel k T` is the image of `R`. The repository embeds this chart in `Proj k[T t]` by an open immersion over `k` (`Singularity.T8ProjSchemeModel.chartToProj`). -/
theorem isQuasiProjectiveOver_of_isAffine (X : Scheme.{u}) [IsAffine X] [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : IsQuasiProjectiveOver k X f := by
  classical
  let R := Γ(X, ⊤)
  let φ : k →+* R := f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let _ : Algebra k R := φ.toAlgebra
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp
      ((HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp ‹_›) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  have : Algebra.FiniteType k R := hφ
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let K := FractionRing R
  let T : Finset K := insert 1 (s.image (algebraMap R K))
  have h1 : (1 : K) ∈ T := Finset.mem_insert_self _ _
  have hC : projectiveChart k T 1 = (IsScalarTower.toAlgHom k R K).range := by
    rw [projectiveChart_one T ((algebraMap R K) '' (s : Set R)) (by simp [T]),
      ← Algebra.map_top, ← hs, AlgHom.map_adjoin]
    rfl
  let C : projModel k T := ⟨projectiveChart k T 1, 1, h1, one_ne_zero, rfl⟩
  let eqv : R ≃ₐ[k] (C : Subalgebra k K) :=
    (AlgEquiv.ofInjective (IsScalarTower.toAlgHom k R K) (IsFractionRing.injective R K)).trans
      (Subalgebra.equivOfEq _ _ hC.symm)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance,
    X.isoSpec.hom ≫ Spec.map eqv.toRingEquiv.toCommRingCatIso.inv ≫ chartToProj C,
    inferInstance, inferInstance, ?_⟩
  have hring : CommRingCat.ofHom (algebraMap k (C : Subalgebra k K)) ≫
      eqv.toRingEquiv.toCommRingCatIso.inv = (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop := by
    ext r
    exact eqv.symm.commutes r
  rw [Category.assoc, Category.assoc, chartToProj_projStructureMap, structureMorphism,
    ← Spec.map_comp, hring, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
    Category.assoc, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.comp_id]

end Affine

/-! ### Lemmas on stalks -/

section Stalks

variable {X Y : Scheme.{u}}

/-- If the stalk map of `φ` at `y` is an isomorphism and `φ y` is a regular point, then `y` is a regular point. -/
lemma mem_regularLocus_of_isIso_stalkMap (φ : Y ⟶ X) (y : Y) [IsIso (φ.stalkMap y)]
    (h : φ y ∈ regularLocus X) : y ∈ regularLocus Y := by
  have : IsRegularLocalRing (X.presheaf.stalk (φ y)) := h
  exact IsRegularLocalRing.of_ringEquiv (asIso (φ.stalkMap y)).commRingCatIsoToRingEquiv

/-- If the stalk map of `φ` at `y` is an isomorphism and `y` is a regular point, then `φ y` is a regular point. -/
lemma mem_regularLocus_of_isIso_stalkMap' (φ : Y ⟶ X) (y : Y) [IsIso (φ.stalkMap y)]
    (h : y ∈ regularLocus Y) : φ y ∈ regularLocus X := by
  have : IsRegularLocalRing (Y.presheaf.stalk y) := h
  exact IsRegularLocalRing.of_ringEquiv (asIso (φ.stalkMap y)).commRingCatIsoToRingEquiv.symm

/-- If `φ` is an isomorphism over `U`, then the preimage of `U ∩ Reg X` is in the regular locus of `Y`. -/
lemma mem_regularLocus_of_isIso_restrict (φ : Y ⟶ X) (U : X.Opens) [IsIso (φ ∣_ U)] (y : Y)
    (hy : φ y ∈ U) (h : φ y ∈ regularLocus X) : y ∈ regularLocus Y := by
  have := isIso_stalkMap_of_isIso_restrict φ U y hy
  exact mem_regularLocus_of_isIso_stalkMap φ y h

/-- A point of an open subscheme `U` is regular if and only if its image in `X` is regular. -/
lemma mem_regularLocus_opens_iff (U : X.Opens) (x : (U : Scheme.{u})) :
    x ∈ regularLocus U ↔ U.ι x ∈ regularLocus X :=
  ⟨mem_regularLocus_of_isIso_stalkMap' U.ι x, mem_regularLocus_of_isIso_stalkMap U.ι x⟩

end Stalks

/-! ### Step 2: the integral case -/

section Integral

variable {k : Type u} [Field k]

/-- A variety over `k` is quasi-compact. -/
lemma compactSpace_of_isVariety {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety X f] :
    CompactSpace X := by
  have : IsNoetherian X := isNoetherian_of_isVariety f
  infer_instance

/-- An integral scheme `Z` with a proper morphism `π : Z ⟶ X` to a variety `X` over `k` is a variety over `k`. -/
lemma isVariety_comp {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral Z]
    (π : Z ⟶ X) [IsProper π] : IsVariety Z (π ≫ f) := by
  have := IsVariety.finiteType (f := f)
  have := IsVariety.quasiCompact (f := f)
  have := IsVariety.separated (f := f)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A nonempty open set `U` of an integral variety `Z` over `k` is a variety over `k`, if `U` is quasi-compact. -/
lemma isVariety_opens {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) [IsVariety Z g] [IsIntegral Z]
    (U : Z.Opens) [Nonempty U] [CompactSpace U] : IsVariety U (U.ι ≫ g) := by
  have := IsVariety.finiteType (f := g)
  have := IsVariety.separated (f := g)
  refine ⟨inferInstance, inferInstance, ?_, inferInstance⟩
  exact quasiCompact_of_compactSpace _

/-- The invariant of the induction in Step 2, for a finite set `T` of affine open subsets of `X`. -/
def StepInvariant (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (T : Finset X.affineOpens) : Prop :=
  ∃ (Z : Scheme.{u}) (π : Z ⟶ X), IsIntegral Z ∧ IsProper π ∧
    (∃ U : X.Opens, (U : Set X) = regularLocus X ∧ IsIso (π ∣_ U)) ∧
    (∀ W : X.affineOpens, (W.1 : Set X).Nonempty →
      IsQuasiProjectiveOver k (π ⁻¹ᵁ W.1) ((π ⁻¹ᵁ W.1).ι ≫ π ≫ f)) ∧
    ∀ W ∈ T, (π ⁻¹ᵁ W.1 : Set Z) ⊆ regularLocus Z

/-- **The base of the induction**: `π = 𝟙 X`. -/
lemma stepInvariant_empty (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [IsIntegral X] : StepInvariant X f ∅ := by
  have := IsVariety.finiteType (f := f)
  refine ⟨X, 𝟙 X, inferInstance, inferInstance,
    ⟨⟨regularLocus X, regularLocus_isOpen_of_field X f⟩, rfl, inferInstance⟩, fun W hW => ?_,
    fun W hW => absurd hW (Finset.notMem_empty W)⟩
  have : IsAffine ((𝟙 X) ⁻¹ᵁ W.1) := W.2.preimage_of_isIso (𝟙 X)
  have : Nonempty ((𝟙 X) ⁻¹ᵁ W.1) := hW.to_subtype
  exact isQuasiProjectiveOver_of_isAffine _ _

/-- The topological Krull dimension of `Z` is at most that of `X`, if `Z` is integral, locally of finite type over `k`, and `π : Z ⟶ X` is an isomorphism over a nonempty open set `U`. -/
lemma topologicalKrullDim_le_of_isIso_restrict {X Z : Scheme.{u}} [IsIntegral Z]
    (g : Z ⟶ Spec (.of k)) [LocallyOfFiniteType g] (π : Z ⟶ X) (U : X.Opens) [IsIso (π ∣_ U)]
    (hU : (U : Set X).Nonempty) : topologicalKrullDim Z ≤ topologicalKrullDim X := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨z, hz⟩ := (π ∣_ U).surjective ⟨x, hx⟩
  have : Nonempty (π ⁻¹ᵁ U) := ⟨z⟩
  rw [← topologicalKrullDim_opens_eq g (π ⁻¹ᵁ U)]
  exact (π ∣_ U).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
    U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

set_option backward.isDefEq.respectTransparency false in
/-- **The step of the induction.** -/
lemma stepInvariant_insert (hE : ExtensionOfModification.{u}) {n : ℕ}
    (h : ProjectiveResolutionInDimOver k n) (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [DecidableEq X.affineOpens] [IsVariety X f] [IsIntegral X] (hX : topologicalKrullDim X ≤ n)
    (T : Finset X.affineOpens)
    (W₀ : X.affineOpens) (hT : StepInvariant X f T) : StepInvariant X f (insert W₀ T) := by
  obtain ⟨Z, π, hZ, hπ, ⟨U, hU, hπU⟩, hq, hreg⟩ := hT
  have := hπU
  have := hZ
  have := hπ
  have := IsVariety.finiteType (f := f)
  let A : Z.Opens := π ⁻¹ᵁ W₀.1
  by_cases hA : (A : Set Z).Nonempty
  swap
  · refine ⟨Z, π, hZ, hπ, ⟨U, hU, hπU⟩, hq, fun W hW => ?_⟩
    rcases Finset.mem_insert.mp hW with rfl | hW
    · intro z hz
      exact absurd ⟨z, hz⟩ hA
    · exact hreg W hW
  have : Nonempty A := hA.to_subtype
  have : CompactSpace A :=
    isCompact_iff_compactSpace.mp
      (QuasiCompact.isCompact_preimage (f := π) _ W₀.1.isOpen W₀.2.isCompact)
  have hZvar : IsVariety Z (π ≫ f) := isVariety_comp f π
  have hAvar : IsVariety A (A.ι ≫ π ≫ f) := isVariety_opens (π ≫ f) A
  have hUne : (U : Set X).Nonempty :=
    ⟨genericPoint X, hU ▸ IsResolution.genericPoint_mem_regularLocus⟩
  have hdimA : topologicalKrullDim A ≤ n :=
    (A.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      (topologicalKrullDim_le_of_isIso_restrict (π ≫ f) π U hUne)).trans hX
  have hW₀ : (W₀.1 : Set X).Nonempty := Exists.elim hA fun z hz => ⟨π z, hz⟩
  obtain ⟨A', ρ, hρ, hqA'⟩ := h A (A.ι ≫ π ≫ f) (hq W₀ hW₀) hdimA
  have hA' : IsIntegral A' := hρ.isIntegral
  have := hρ.proper
  -- The regular locus of `Z`.
  let P : Z.Opens := ⟨regularLocus Z, regularLocus_isOpen_of_field Z (π ≫ f)⟩
  have hPne : (P : Set Z).Nonempty := ⟨genericPoint Z, IsResolution.genericPoint_mem_regularLocus⟩
  obtain ⟨UA, hUA, hρUA⟩ := hρ.isIso_over
  have := hρUA
  have hle : A.ι ⁻¹ᵁ P ≤ UA := fun a ha => by
    rw [← SetLike.mem_coe, hUA]
    exact (mem_regularLocus_opens_iff A a).mpr ha
  have hρP : IsIso (ρ ∣_ (A.ι ⁻¹ᵁ P)) := isIso_restrict_of_le ρ hle
  obtain ⟨Z', ρ', hZ', hρ', hρ'P, ⟨e, -⟩, hq'⟩ :=
    hE k Z (π ≫ f) hZ A P le_rfl hPne (hq W₀ hW₀) A' ρ hA' inferInstance (by simpa using hqA') hρP
  have := hρ'P
  have := hρ'
  have := hZ'
  refine ⟨Z', ρ' ≫ π, hZ', inferInstance, ⟨U, hU, ?_⟩, fun W hWne => ?_, fun W hW => ?_⟩
  · -- `ρ' ≫ π` is an isomorphism over the regular locus of `X`.
    have hle' : π ⁻¹ᵁ U ≤ P := fun z hz =>
      mem_regularLocus_of_isIso_restrict π U z hz (by rw [← hU]; exact hz)
    have : IsIso (ρ' ∣_ (π ⁻¹ᵁ U)) := isIso_restrict_of_le ρ' hle'
    rw [morphismRestrict_comp]
    infer_instance
  · -- Quasi-projectivity over each affine open set.
    simpa using hq' (π ⁻¹ᵁ W.1) (hq W hWne)
  · -- Regularity over the sets of `insert W₀ T`.
    rcases Finset.mem_insert.mp hW with rfl | hW
    · intro z hz
      let a : (ρ' ⁻¹ᵁ A).toScheme := ⟨z, hz⟩
      have h1 : e.inv a ∈ regularLocus A' := hρ.regular (e.inv a)
      have h2 : a ∈ regularLocus (ρ' ⁻¹ᵁ A).toScheme :=
        mem_regularLocus_of_isIso_stalkMap e.inv a h1
      exact (mem_regularLocus_opens_iff (ρ' ⁻¹ᵁ A) a).mp h2
    · intro z hz
      exact mem_regularLocus_of_isIso_restrict ρ' P z (hreg W hW hz) (hreg W hW hz)

/-- **Step 2 of the proof of Theorem 7.1 of note 45.** Assume `H_n(K)` and `ExtensionOfModification`. Then each integral variety over `k` of dimension at most `n` has a resolution. -/
theorem resolution_of_integral_of_projectiveResolution (hE : ExtensionOfModification.{u}) {n : ℕ}
    (h : ProjectiveResolutionInDimOver k n)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X]
    (hX : topologicalKrullDim X ≤ n) : ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π := by
  classical
  have := compactSpace_of_isVariety f
  -- A finite cover of `X` by affine open sets.
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun W : X.affineOpens => (W.1 : Set X))
    (fun W => W.1.isOpen) (fun x _ => by
      obtain ⟨_, ⟨W, hW, rfl⟩, hx, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, hx⟩)
  have key : ∀ S : Finset X.affineOpens, StepInvariant X f S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact stepInvariant_empty X f
    | insert W S _ ih => exact stepInvariant_insert hE h X f hX S W ih
  obtain ⟨Z, π, hZ, hπ, ⟨U, hU, hπU⟩, -, hreg⟩ := key T
  have := hπU
  have := hZ
  refine ⟨Z, π, ⟨fun z => ?_, hπ, ⟨U, hU, hπU⟩, ?_⟩⟩
  · -- `Z` is regular.
    obtain ⟨W, hW, hzW⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (π z)))
    exact hreg W hW hzW
  · -- The preimage of the regular locus is dense.
    obtain ⟨x, hx⟩ : (U : Set X).Nonempty :=
      ⟨genericPoint X, hU ▸ IsResolution.genericPoint_mem_regularLocus⟩
    obtain ⟨z, -⟩ := (π ∣_ U).surjective ⟨x, hx⟩
    rw [← hU]
    exact (π ⁻¹ᵁ U).isOpen.dense ⟨z.1, z.2⟩

/-- **`H_n(K)` gives `Res_n(K)`**, from `ExtensionOfModification` (note 45, Theorem 7.1, for one field `k`). -/
theorem resolutionInDimOver_of_projectiveResolutionInDimOver (hE : ExtensionOfModification.{u})
    {n : ℕ} (h : ProjectiveResolutionInDimOver k n) :
    ResolutionInDimOver k n :=
  fun X f _ hX => resolution_of_integralResolution
    (fun X f _ _ hX => resolution_of_integral_of_projectiveResolution hE h X f hX) X f hX

end Integral

/-- **Theorem 7.1 of note 45** (`resolution_of_projectiveResolution`), from the standard fact `ExtensionOfModification`. For each field `k` and each `n`, `H_n(K)` gives `Res_n(K)`. -/
theorem resolution_of_projectiveResolution_of_standard (hE : ExtensionOfModification.{u}) :
    resolution_of_projectiveResolution.{u} :=
  fun _ _ _ h => resolutionInDimOver_of_projectiveResolutionInDimOver hE h

/-! ### The induction with `ExtensionOfModification` in place of Theorem 7.1 -/

section Induction

variable {p n : ℕ}

/-- **`H(p, n)` gives `Res(p, n)`**, from `ExtensionOfModification`. -/
theorem resolutionInDim_of_projectiveResolutionInDim_of_standard
    (hE : ExtensionOfModification.{u})
    (h : ProjectiveResolutionInDim.{u} p n) : ResolutionInDim.{u} p n :=
  resolutionInDim_of_projectiveResolutionInDim (resolution_of_projectiveResolution_of_standard hE)
    h

/-- `patchInDim_of_patchStepProj` with `ExtensionOfModification` in place of Theorem 7.1. -/
theorem patchInDim_of_patchStepProj_standard {N : ℕ} (hE : ExtensionOfModification.{u})
    (h3 : ProjectiveResolutionInDim.{u} p 3)
    (hstep : ∀ n, 4 ≤ n → n ≤ N → PatchStepProjInDim.{u} p n) :
    ∀ n ≤ N, PatchInDim.{u} p n :=
  patchInDim_of_patchStepProj (resolution_of_projectiveResolution_of_standard hE) h3 hstep

/-- **Note 45, Corollary 8.3**, with `ExtensionOfModification` in place of Theorem 7.1. The other hypotheses are the inputs F6, F7 and F8 (`hC`), Theorem 6.2 of note 45 (`h62`) and the projective steps. -/
theorem patchInDim_of_patchStepProj_inputs_standard {N : ℕ} (hC : ProjectiveInputsThree.{u})
    (h62 : h_three_iff_lu_three.{u}) (hE : ExtensionOfModification.{u})
    (hstep : ∀ n, 4 ≤ n → n ≤ N → PatchStepProjInDim.{u} p n) :
    ∀ n ≤ N, PatchInDim.{u} p n :=
  patchInDim_of_patchStepProj_inputs hC h62 (resolution_of_projectiveResolution_of_standard hE)
    hstep

/-- `patchInDim_le_three` with `ExtensionOfModification` in place of Theorem 7.1. -/
theorem patchInDim_le_three_standard (hC : ProjectiveInputsThree.{u})
    (h62 : h_three_iff_lu_three.{u}) (hE : ExtensionOfModification.{u}) (hn : n ≤ 3) :
    PatchInDim.{u} p n :=
  patchInDim_le_three hC h62 (resolution_of_projectiveResolution_of_standard hE) hn

/-- `g8_of_patchStepProj` with `ExtensionOfModification` in place of Theorem 7.1. -/
theorem g8_of_patchStepProj_standard (hC : ProjectiveInputsThree.{u})
    (h62 : h_three_iff_lu_three.{u}) (hE : ExtensionOfModification.{u})
    (hstep : ∀ p n : ℕ, p.Prime → 4 ≤ n → PatchStepProjInDim.{u} p n) : G8.{u} :=
  g8_of_patchStepProj hC h62 (resolution_of_projectiveResolution_of_standard hE) hstep

end Induction

end Singularity.General.G8Patching
