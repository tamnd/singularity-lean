/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.AffineDimension
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Topology.KrullDimension

/-!
# The dimension of an integral scheme of finite type over a field

This file proves map node SG0000002Y for schemes. Let `k` be a field and let `X` be an integral scheme that is locally of finite type over `k`. Then each nonempty open subset of `X` has the dimension of `X`. This dimension is the transcendence degree of the function field `K(X)` over `k`.

Here the dimension of a space is its topological Krull dimension. The field `K(X)` is a `k`-algebra through the structure morphism `f : X → Spec k` (`Singularity.functionFieldAlgebra`). The map sends `a ∈ k` to the germ at the generic point of the global section `f^*(a)`.

## The proof

In a quasi-sober `T0` space, the closed irreducible sets correspond to the points. Thus the dimension of the space is the supremum of the coheights of its points in the specialization order (`Singularity.topologicalKrullDim_eq_iSup_coheight`). An open embedding keeps the coheight of a point. Thus the dimension of an open subset `U` is the supremum of the coheights of the points of `U` (`Singularity.topologicalKrullDim_isOpen_eq_iSup`). It follows that if each nonempty set of a basis has dimension `d`, then each nonempty open set has dimension `d` (`Singularity.topologicalKrullDim_isOpen_eq_of_isTopologicalBasis`).

The affine open sets of `X` are a basis. Let `V` be a nonempty affine open set. Then `V` is homeomorphic to `Spec Γ(X, V)`, so the dimension of `V` is the Krull dimension of `Γ(X, V)`. The ring `Γ(X, V)` is a domain of finite type over `k`, and `K(X)` is its fraction field. Thus the affine case (`Singularity.ringKrullDim_eq_toENat_trdeg`) gives that the dimension of `V` is the transcendence degree of `K(X)` over `k`.

## Main results

* `Singularity.topologicalKrullDim_isOpen_eq_toENat_trdeg`: each nonempty open subset of `X` has dimension `trdeg_k K(X)`.
* `Singularity.topologicalKrullDim_eq_toENat_trdeg`: the dimension of `X` is `trdeg_k K(X)`.
* `Singularity.topologicalKrullDim_isOpen_eq`: each nonempty open subset of `X` has the dimension of `X`.
* `Singularity.topologicalKrullDim_opens_eq`: the same claim for a nonempty open set `U : X.Opens`.
* `Singularity.topologicalKrullDim_le_of_isIso_restrict`: an integral scheme of finite type over `k` that is isomorphic over a nonempty open set of `X` has dimension at most that of `X`.
-/

open AlgebraicGeometry CategoryTheory Order Topology TopologicalSpace

universe u v

namespace Singularity

section Topology

variable {T : Type*} [TopologicalSpace T] [QuasiSober T] [T0Space T]

attribute [local instance] specializationOrder

/-- Let `T` be a quasi-sober `T0` space. Then the topological Krull dimension of `T` is the supremum of the coheights of the points of `T` in the specialization order. -/
theorem topologicalKrullDim_eq_iSup_coheight :
    topologicalKrullDim T = ⨆ x : T, (coheight x : WithBot ℕ∞) := by
  show krullDim (IrreducibleCloseds T) = _
  rw [krullDim_eq_of_orderIso irreducibleSetEquivPoints, krullDim_eq_iSup_coheight]

/-- Let `T` be a quasi-sober `T0` space and let `U` be an open subset of `T`. Then the topological Krull dimension of `U` is the supremum of the coheights of the points of `U` in the specialization order of `T`. -/
theorem topologicalKrullDim_isOpen_eq_iSup {U : Set T} (hU : IsOpen U) :
    topologicalKrullDim U = ⨆ x ∈ U, (coheight x : WithBot ℕ∞) := by
  have : QuasiSober U := hU.isOpenEmbedding_subtypeVal.quasiSober
  rw [topologicalKrullDim_eq_iSup_coheight, iSup_subtype']
  exact iSup_congr fun x =>
    congrArg _ (hU.isOpenEmbedding_subtypeVal.coheight_eq Subtype.val).symm

/-- Let `T` be a quasi-sober `T0` space covered by open subsets `U i`. Then the topological Krull dimension of `T` is the supremum of those of the `U i`. -/
theorem topologicalKrullDim_eq_iSup_of_cover {ι : Type*} {U : ι → Set T} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) : topologicalKrullDim T = ⨆ i, topologicalKrullDim (U i) := by
  simp_rw [topologicalKrullDim_isOpen_eq_iSup (hU _), topologicalKrullDim_eq_iSup_coheight]
  refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun i => iSup₂_le fun x _ =>
    le_iSup (fun y : T => (coheight y : WithBot ℕ∞)) x)
  obtain ⟨i, hi⟩ := hcov x
  exact le_iSup_of_le i (le_iSup₂ (f := fun y (_ : y ∈ U i) => (coheight y : WithBot ℕ∞)) x hi)

/-- Let `T` be a quasi-sober `T0` space with a topological basis `B`. If each nonempty set of `B` has topological Krull dimension `d`, then each nonempty open subset of `T` has topological Krull dimension `d`. -/
theorem topologicalKrullDim_isOpen_eq_of_isTopologicalBasis {B : Set (Set T)}
    (hB : IsTopologicalBasis B) {d : WithBot ℕ∞}
    (h : ∀ V ∈ B, V.Nonempty → topologicalKrullDim V = d) {U : Set T} (hU : IsOpen U)
    (hne : U.Nonempty) : topologicalKrullDim U = d := by
  rw [topologicalKrullDim_isOpen_eq_iSup hU]
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    obtain ⟨V, hVB, hxV, -⟩ := hB.exists_subset_of_mem_open hx hU
    rw [← h V hVB ⟨x, hxV⟩, topologicalKrullDim_isOpen_eq_iSup (hB.isOpen hVB)]
    exact le_iSup₂ (f := fun y (_ : y ∈ V) => (coheight y : WithBot ℕ∞)) x hxV
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hU
    rw [← h V hVB ⟨x, hxV⟩, topologicalKrullDim_isOpen_eq_iSup (hB.isOpen hVB)]
    exact iSup₂_mono' fun y hy => ⟨y, hVU hy, le_rfl⟩

end Topology

section FractionRing

variable (k : Type u) (A : Type v) (K : Type v) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [CommRing K] [IsDomain K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
  [IsFractionRing A K]

/-- Let `A` be a domain over a field `k` and let `K` be a fraction field of `A`. Then `K` has the transcendence degree of `A` over `k`, because `K` is algebraic over `A`. -/
theorem trdeg_eq_of_isFractionRing : Algebra.trdeg k K = Algebra.trdeg k A := by
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective A K)
  have : Algebra.IsAlgebraic A K :=
    IsLocalization.isAlgebraic (R := A) (S := K) (M := nonZeroDivisors A)
  have h := lift_trdeg_add_eq k A K
  rw [trdeg_eq_zero (R := A) (A := K), Cardinal.lift_zero, add_zero, Cardinal.lift_inj] at h
  exact h.symm

end FractionRing

section Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

/-- Let `X` be an integral scheme with a morphism `f : X → Spec k`. This is the `k`-algebra structure on the function field `K(X)` given by `f`. The map sends `a ∈ k` to the germ at the generic point of the global section `f^*(a)`. -/
@[instance_reducible]
noncomputable def functionFieldAlgebra : Algebra k X.functionField :=
  ((X.presheaf.germ ⊤ (genericPoint X) (Opens.mem_top _)).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)).toAlgebra

/-- Let `X` be an integral scheme that is locally of finite type over a field `k`, and let `V` be a nonempty affine open subset of `X`. Then the topological Krull dimension of `V` is the transcendence degree of the function field `K(X)` over `k`. -/
theorem topologicalKrullDim_isAffineOpen_eq [LocallyOfFiniteType f] {V : X.Opens}
    (hV : IsAffineOpen V) [Nonempty V] :
    letI := functionFieldAlgebra f
    topologicalKrullDim V = ((Algebra.trdeg k X.functionField).toENat : WithBot ℕ∞) := by
  let _ := functionFieldAlgebra f
  let φ : k →+* Γ(X, V) := (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f
      ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  let _ : Algebra k Γ(X, V) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(X, V) := hφ
  have hg : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  have e : f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) (Opens.mem_top _) =
      f.appLE ⊤ V le_top ≫ X.presheaf.germ V (genericPoint X) hg := by
    have h := TopCat.Presheaf.germ_res X.presheaf (homOfLE (le_top : V ≤ f ⁻¹ᵁ ⊤))
      (genericPoint X) hg
    exact (congrArg (f.app ⊤ ≫ ·) h).symm.trans (Category.assoc _ _ _).symm
  have : IsScalarTower k Γ(X, V) X.functionField := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    show (X.presheaf.germ ⊤ (genericPoint X) (Opens.mem_top _)).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom) =
      (X.germToFunctionField V).hom.comp
        ((f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
      ← CommRingCat.hom_comp, e]
    rfl
  have : IsFractionRing Γ(X, V) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  have h1 : topologicalKrullDim V = ringKrullDim Γ(X, V) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, V)]
    change _ = topologicalKrullDim (Spec Γ(X, V))
    exact IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph
  rw [h1, ringKrullDim_eq_toENat_trdeg k Γ(X, V),
    trdeg_eq_of_isFractionRing k Γ(X, V) X.functionField]

/-- Let `X` be an integral scheme that is locally of finite type over a field `k`, and let `U` be a nonempty open subset of `X`. Then the topological Krull dimension of `U` is the transcendence degree of the function field `K(X)` over `k`. Here `K(X)` is a `k`-algebra through `f` (`Singularity.functionFieldAlgebra`). -/
theorem topologicalKrullDim_isOpen_eq_toENat_trdeg [LocallyOfFiniteType f] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) :
    letI := functionFieldAlgebra f
    topologicalKrullDim U = ((Algebra.trdeg k X.functionField).toENat : WithBot ℕ∞) := by
  refine topologicalKrullDim_isOpen_eq_of_isTopologicalBasis X.isBasis_affineOpens ?_ hU hne
  rintro _ ⟨W, hW, rfl⟩ ⟨x, hx⟩
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  exact topologicalKrullDim_isAffineOpen_eq f hW

/-- Let `X` be an integral scheme that is locally of finite type over a field `k`. Then the topological Krull dimension of `X` is the transcendence degree of the function field `K(X)` over `k`. Here `K(X)` is a `k`-algebra through `f` (`Singularity.functionFieldAlgebra`). This is map node SG0000002Y. -/
theorem topologicalKrullDim_eq_toENat_trdeg [LocallyOfFiniteType f] :
    letI := functionFieldAlgebra f
    topologicalKrullDim X = ((Algebra.trdeg k X.functionField).toENat : WithBot ℕ∞) := by
  rw [← IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph]
  exact topologicalKrullDim_isOpen_eq_toENat_trdeg f isOpen_univ Set.univ_nonempty

/-- Let `X` be an integral scheme that is locally of finite type over a field `k`, and let `U` be a nonempty open subset of `X`. Then `U` has the topological Krull dimension of `X`. -/
theorem topologicalKrullDim_isOpen_eq [LocallyOfFiniteType f] {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) : topologicalKrullDim U = topologicalKrullDim X :=
  (topologicalKrullDim_isOpen_eq_toENat_trdeg f hU hne).trans
    (topologicalKrullDim_eq_toENat_trdeg f).symm

/-- Let `X` be an integral scheme that is locally of finite type over a field `k`, and let `U` be a nonempty open subset of `X`, seen in `X.Opens`. Then `U` has the topological Krull dimension of `X`. -/
theorem topologicalKrullDim_opens_eq [LocallyOfFiniteType f] (U : X.Opens) [Nonempty U] :
    topologicalKrullDim U = topologicalKrullDim X :=
  topologicalKrullDim_isOpen_eq f U.isOpen (Set.nonempty_coe_sort.mp ‹_›)

end Scheme

/-- The topological Krull dimension of `Z` is at most that of `X`, if `Z` is integral, locally of finite type over `k`, and `π : Z ⟶ X` is an isomorphism over a nonempty open set `U`. -/
theorem topologicalKrullDim_le_of_isIso_restrict {k : Type u} [Field k] {X Z : Scheme.{u}}
    [IsIntegral Z] (g : Z ⟶ Spec (.of k)) [LocallyOfFiniteType g] (π : Z ⟶ X) (U : X.Opens)
    [IsIso (π ∣_ U)] (hU : (U : Set X).Nonempty) :
    topologicalKrullDim Z ≤ topologicalKrullDim X := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨z, hz⟩ := (π ∣_ U).surjective ⟨x, hx⟩
  have : Nonempty (π ⁻¹ᵁ U) := ⟨z⟩
  rw [← topologicalKrullDim_opens_eq g (π ⁻¹ᵁ U)]
  exact (π ∣_ U).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
    U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

end Singularity
