/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedPair
import Singularity.Scheme.Dimension
import Singularity.Scheme.Reduction
import Singularity.Statements.Control

/-!
# Closure frames

Definition 11.4.8 of Volume 10 of the handbook. Let `A = (X, π, c)` be a link frame and `Y ⊊ X` a `T`-stable integral closed subset that meets `V(π)`, with normalization `ν : Ỹ ⟶ Y`. A closure frame of `A` along `Y` is a link frame `Z = (Ỹ, π_Z, c_Z)` on which the torus acts through its action on `Y`, whose boundary contains `ν⁻¹ V(π)` if `Y ⊄ V(π)`, and whose flows are induced by flows `θ_i` of `c` that preserve the local rings `𝒪_{X,y}` for `y ∈ Y` and leave `Y` invariant, with radii at most `Λ_i`. This file states the definition and proves the parts `n(Z) ≤ n(A)` and `n(Z) + j(Z) < n(A) + j(A)` of Proposition 11.2.3(2) for it.

## The choices

`LinkFrame.ClosureFrame A` records `Y` as an ideal sheaf `I` of `X` whose closed subscheme is integral, invariant under the torus (`LinkFrame.IsInvariant`), with support not all of `X` and meeting the support of `π`, together with the frame `Z`, a normalization `ν : Ỹ ⟶ V(I)` (`Singularity.IsNormalization`) and the structure morphism of `Ỹ` through `X`.

1. The torus of `Z` is the torus of `A`: the ranks agree, and a germ of `X` at the image of a point `z ∈ Ỹ` that is homogeneous of weight `ℓ` in `K(X)` has image in `K(Ỹ)` homogeneous of weight `ℓ`. The action need not be faithful, and the definition does not ask that every weight of `Z` comes from this.
2. The boundary condition: if the support of `I` is not contained in the support of `π`, the support of `π_Z` contains the inverse image of that of `π`. That `π_Z` is invariant and invertible and that `Ỹ` is regular off its support are fields of `Z` as a link frame.
3. The flows of `Z` are indexed by `Fin r(Z)` and assigned flows `θ_{i'}` of `A` with `Λ_Z,i ≤ Λ_{i'}`. That `θ_{i'}` preserves `𝒪_{X,y}` and induces the flow of `Z` is stated at the points `z` of `Ỹ`, with `y` the image of `z` in `X`: every germ `g ∈ 𝒪_{X,y}` has `θ_{i',m}(g) = h` for a germ `h ∈ 𝒪_{X,y}`, and the coefficient of degree `m` of the flow of `Z` at the image of `g` in `𝒪_{Ỹ,z}` is the image of `h`. Since `ν` is finite and birational it is surjective, so every `y ∈ Y` is such an image. Invariance of `Y` follows: a germ `g` of `I` maps to `0` in `𝒪_{Ỹ,z}`, so `h` maps to `0`, and since `𝒪_{Y,y}` injects into `𝒪_{Ỹ,z}` the germ `h` lies in `I`. The definition does not state it again.

The book says that `n(Z)` and `j(Z)` are computed from `k(Y)`; here they are the invariants of the frame `Z`. So `Z ∈ B_cl(A)` if and only if `m(Z) ≤ m(A)`; the book leaves open whether some closure frame along `Y` satisfies this, and it is not proved here. Question 11.4.9 stays the hypothesis `LinkFrame.FrameSystem.Closure` of Statement P.

## The proof

`dim X = trdeg_k K(X) = n(A) + j(A)` (`topologicalKrullDim_eq_toENat_trdeg` and Lemma 11.1.2(4), `LinkFrame.trdeg_eq`), and the same holds for `Z`. The normalization is an isomorphism over a dense open subset of `Y`, so `dim Ỹ ≤ dim Y` (`topologicalKrullDim_le_of_isIso_restrict`). The closed subset `Y` is irreducible and not all of the irreducible space `X`, so `dim Y + 1 ≤ dim X`: the closed embedding maps chains of irreducible closed subsets of `Y` to chains below `Y` in `X`, and `Y < X` extends each of them.

For `n(Z) ≤ n(A)`, let `η` be the generic point of `Ỹ` and `ξ` its image in `X`. The map `𝒪_{X,ξ} → K(Ỹ)` is onto, since `ν` is an isomorphism near `η` and `Y` is a closed subscheme. Let `N` be the lattice spanned by the weights `ℓ` with `K(X)_ℓ ≠ 0` and `K(Ỹ)_ℓ ≠ 0`, of rank `s ≤ j(Z)`, and `F = K(X)^T(t_1, ..., t_s)` for nonzero `t_i ∈ K(X)_{ℓ_i}` and a basis `ℓ_i` of `N`, so `trdeg_k F ≤ n(A) + s`. A section on the torus stable affine open set `U ∋ ξ` of the frame is a sum of homogeneous sections. A homogeneous section with nonzero image in `K(Ỹ)` has its weight in `N`, because the torus of `Z` is that of `A`, so it lies in `F`. As `𝒪_{X,ξ}` is a localization of `Γ(U)`, the field `K(Ỹ)` is the fraction field of the image of the subring `𝒪_{X,ξ} ∩ F` of `F`. Hence `n(Z) + j(Z) = trdeg_k K(Ỹ) ≤ trdeg_k F ≤ n(A) + j(Z)`.

## Main definitions

* `Singularity.LinkFrame.ClosureFrame`: a closure frame of `A` (Definition 11.4.8).

## Main results

* `Singularity.topologicalKrullDim_add_one_le_of_isClosedEmbedding`: a closed embedding of an irreducible space into an irreducible space that is not surjective raises the dimension by at least one.
* `Singularity.LinkFrame.topologicalKrullDim_eq`: `dim X = n(A) + j(A)`.
* `Singularity.LinkFrame.mem_adjoin_of_mem_weight`: an element of `K_{ℓ'}`, for `ℓ'` in the span of the weights `ℓ_i` of nonzero `t_i ∈ K_{ℓ_i}`, lies in `K^T(t_1, ..., t_m)`.
* `Singularity.LinkFrame.trdeg_adjoin_le`: `trdeg_{K^T} K^T(t_1, ..., t_m) ≤ m`.
* `Singularity.LinkFrame.ClosureFrame.stalkMap_genericPoint_surjective`: `𝒪_{X,ξ} → K(Ỹ)` is onto.
* `Singularity.LinkFrame.ClosureFrame.n_le`: `n(Z) ≤ n(A)` (Proposition 11.2.3(2)).
* `Singularity.LinkFrame.ClosureFrame.n_add_j_lt`: `n(Z) + j(Z) < n(A) + j(A)` (Proposition 11.2.3(2)).
-/

open AlgebraicGeometry CategoryTheory PowerSeries TopologicalSpace Topology

universe u

namespace Singularity

/-- Let `f : Y → T` be a closed embedding of an irreducible space into an irreducible space that is not surjective. Then `dim Y + 1 ≤ dim T`. -/
theorem topologicalKrullDim_add_one_le_of_isClosedEmbedding {Y T : Type*} [TopologicalSpace Y]
    [TopologicalSpace T] [IrreducibleSpace Y] [IrreducibleSpace T] {f : Y → T}
    (hf : IsClosedEmbedding f) (hs : Set.range f ≠ Set.univ) :
    topologicalKrullDim Y + 1 ≤ topologicalKrullDim T := by
  let cY : IrreducibleCloseds Y := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  let cT : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  have hlt : IrreducibleCloseds.map f hf.continuous cY < cT := by
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.1 (Set.subset_univ _)) fun h => hs ?_
    have h' := congrArg (fun c : IrreducibleCloseds T => (c : Set T)) h
    simpa [cY, cT, Set.image_univ, hf.isClosed_range.closure_eq] using h'
  have hY : topologicalKrullDim Y ≤ Order.height (IrreducibleCloseds.map f hf.continuous cY) := by
    rw [topologicalKrullDim, Order.krullDim_eq_iSup_height]
    exact iSup_le fun c => WithBot.coe_le_coe.2 ((Order.height_le_height_apply_of_strictMono _
      (IrreducibleCloseds.map_strictMono_of_isInducing hf.isInducing) c).trans
      (Order.height_mono (IrreducibleCloseds.map_mono hf.continuous
        (SetLike.coe_subset_coe.1 (Set.subset_univ _)))))
  calc topologicalKrullDim Y + 1
      ≤ ((Order.height (IrreducibleCloseds.map f hf.continuous cY) + 1 : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add, WithBot.coe_one]
        gcongr
    _ ≤ Order.height cT := WithBot.coe_le_coe.2 (Order.height_add_one_le hlt)
    _ ≤ topologicalKrullDim T := Order.height_le_krullDim cT

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- Let `t_i ∈ K_{ℓ_i}` be nonzero. An element of `K_{ℓ'}` with `ℓ'` in the span of the `ℓ_i` lies in `K^T(t_1, ..., t_m)`: it is `c t^e` with `c ∈ K^T` and `ℓ' = Σ e_i ℓ_i` (Lemma 11.1.2(2)). -/
theorem mem_adjoin_of_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (ht0 : ∀ i, t i ≠ 0)
    {ℓ' : Fin A.rank → ℤ} (hℓ' : ℓ' ∈ Submodule.span ℤ (Set.range ℓ)) {y : A.X.functionField}
    (hy : y ∈ A.weight ℓ') : y ∈ IntermediateField.adjoin A.invariantField (Set.range t) := by
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hℓ'
  have hte := A.prod_zpow_mem_weight ht e
  rw [he] at hte
  obtain ⟨c, hc, rfl⟩ := (A.mem_weight_iff_exists_mul hte
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i))).1 hy
  exact mul_mem (IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : A.invariantField))
    (prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _)

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The field `K^T(t_1, ..., t_m)` generated by `m` elements of `K` over `K^T` has transcendence degree at most `m` over `K^T`: it is the fraction field of a quotient of a polynomial ring in `m` variables. -/
theorem trdeg_adjoin_le {m : ℕ} (t : Fin m → A.X.functionField) :
    Algebra.trdeg A.invariantField (IntermediateField.adjoin A.invariantField (Set.range t)) ≤ m := by
  rw [trdeg_eq_of_isFractionRing A.invariantField (Algebra.adjoin A.invariantField (Set.range t)),
    Algebra.adjoin_range_eq_range_aeval]
  refine (trdeg_le_of_surjective (MvPolynomial.aeval t).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)).trans ?_
  simp [MvPolynomial.trdeg_of_isDomain]

/-- The dimension of the variety of a link frame is `n(A) + j(A)`: it is `trdeg_k K` (`topologicalKrullDim_eq_toENat_trdeg`), and `trdeg_k K = n(A) + j(A)` (Lemma 11.1.2(4)). -/
theorem topologicalKrullDim_eq :
    topologicalKrullDim A.X = (((A.n + A.j : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hdim : topologicalKrullDim A.X =
      ((@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toENat : WithBot ℕ∞) :=
    topologicalKrullDim_eq_toENat_trdeg A.toBase
  rw [hdim, A.trdeg_eq, ← Nat.cast_add, Cardinal.toENat_nat]

/-- A closure frame `Z` of the link frame `A = (X, π, c)` along `Y` (Definition 11.4.8). Here `Y ⊊ X` is the closed subscheme of the ideal sheaf `ideal`, integral, invariant under the torus and meeting `V(π)`, and `Z` is a link frame on the normalization `ν : Ỹ ⟶ Y`, over `k` through `X`, such that:

* the torus of `Z` is that of `A`: the ranks agree, and the image in `K(Ỹ)` of a germ of `X` at the image of a point of `Ỹ` that is homogeneous of weight `ℓ` in `K(X)` is homogeneous of weight `ℓ`;
* if `Y ⊄ V(π)`, then `V(π_Z) ⊇ ν⁻¹ V(π)`;
* each flow of `Z` is induced by a flow `θ_{i'}` of `A` with a radius at most `Λ_{i'}`: at each point `z` of `Ỹ` over `y ∈ X`, `θ_{i'}` maps `𝒪_{X,y}` into `𝒪_{X,y}⟦ε⟧`, and the flow of `Z` maps the image of a germ `g` to the image of `θ_{i'}(g)`.

The last clause implies that `θ_{i'}` leaves `Y` invariant (see the module docstring). -/
structure ClosureFrame where
  /-- The ideal sheaf of `Y`. -/
  ideal : A.X.IdealSheafData
  [isIntegral : IsIntegral ideal.subscheme]
  isInvariant : A.IsInvariant ideal
  support_ne_univ : (ideal.support : Set A.X) ≠ Set.univ
  meets_boundary : ((ideal.support : Set A.X) ∩ A.boundary.support).Nonempty
  /-- The closure frame `Z`. -/
  frame : LinkFrame.{u} k
  /-- The normalization `ν : Ỹ ⟶ Y`. -/
  ν : frame.X ⟶ ideal.subscheme
  isNormalization : IsNormalization ν
  toBase_eq : frame.toBase = ν ≫ ideal.subschemeι ≫ A.toBase
  rank_eq : frame.rank = A.rank
  weight_stalkMap : ∀ (z : frame.X) (ℓ : Fin A.rank → ℤ)
    (g : A.X.presheaf.stalk ((ν ≫ ideal.subschemeι) z)),
    algebraMap _ A.X.functionField g ∈ A.weight ℓ →
      algebraMap _ frame.X.functionField (((ν ≫ ideal.subschemeι).stalkMap z).hom g) ∈
        frame.weight (ℓ ∘ Fin.cast rank_eq)
  boundary_support : ¬ (ideal.support : Set A.X) ⊆ A.boundary.support →
    ⇑(ν ≫ ideal.subschemeι) ⁻¹' (A.boundary.support : Set A.X) ⊆ frame.boundary.support
  /-- The flow `θ_{i'}` of `A` that induces the flow `i` of `Z`. -/
  flowIndex : Fin frame.chainLength → Fin A.chainLength
  radius_le : ∀ i, frame.radius i ≤ A.radius (flowIndex i)
  flow_stalkMap : ∀ i (z : frame.X) (g : A.X.presheaf.stalk ((ν ≫ ideal.subschemeι) z)) (m : ℕ),
    ∃ h : A.X.presheaf.stalk ((ν ≫ ideal.subschemeι) z),
      coeff m (A.flow (flowIndex i) (algebraMap _ _ g)) = algebraMap _ _ h ∧
      coeff m (frame.flow i (algebraMap _ _ (((ν ≫ ideal.subschemeι).stalkMap z).hom g))) =
        algebraMap _ _ (((ν ≫ ideal.subschemeι).stalkMap z).hom h)

namespace ClosureFrame

attribute [instance] ClosureFrame.isIntegral

variable {A} (C : A.ClosureFrame)

/-- Proposition 11.2.3(2) for a closure frame `Z` of `A`: `n(Z) + j(Z) < n(A) + j(A)`. Both sides are dimensions (`LinkFrame.topologicalKrullDim_eq`), the normalization does not raise the dimension, and the proper closed subset `Y` of the irreducible `X` has smaller dimension. -/
theorem n_add_j_lt : C.frame.n + C.frame.j < A.n + A.j := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  obtain ⟨U, hU, -, hiso⟩ := C.isNormalization.birational
  have h1 := topologicalKrullDim_le_of_isIso_restrict C.frame.toBase C.ν U hU.nonempty
  have h2 := topologicalKrullDim_add_one_le_of_isClosedEmbedding
    C.ideal.subschemeι.isClosedEmbedding (by rw [C.ideal.range_subschemeι]; exact C.support_ne_univ)
  have h : topologicalKrullDim C.frame.X + 1 ≤ topologicalKrullDim A.X := by
    refine le_trans ?_ h2
    gcongr
  rw [C.frame.topologicalKrullDim_eq, A.topologicalKrullDim_eq, ← WithBot.coe_one,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at h
  omega

/-- The map `𝒪_{X,ξ} → 𝒪_{Ỹ,η}` at the generic point `η` of `Ỹ` is surjective: the normalization is an isomorphism near `η`, and `Y` is a closed subscheme of `X`. -/
theorem stalkMap_genericPoint_surjective :
    Function.Surjective ((C.ν ≫ C.ideal.subschemeι).stalkMap (genericPoint C.frame.X)).hom := by
  obtain ⟨U, -, hU, _⟩ := C.isNormalization.birational
  have hη : genericPoint C.frame.X ∈ C.ν ⁻¹ᵁ U :=
    ((genericPoint_spec _).mem_open_set_iff (C.ν ⁻¹ᵁ U).isOpen).2 (by simpa using hU.nonempty)
  have := Reduction.isIso_stalkMap_of_isIso_restrict C.ν U _ hη
  intro y
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (C.ν.stalkMap _)).2 y
  obtain ⟨b, rfl⟩ := C.ideal.subschemeι.stalkMap_surjective _ a
  exact ⟨b, by rw [Scheme.Hom.stalkMap_comp]; rfl⟩

/-- Proposition 11.2.3(2) for a closure frame `Z` of `A`: `n(Z) ≤ n(A)`. Let `η` be the generic point of `Ỹ` and `ξ` its image in `X`, so that `𝒪_{X,ξ} → K(Ỹ)` is onto. Let `N` be the lattice spanned by the weights `ℓ` with `K(X)_ℓ ≠ 0` and `K(Ỹ)_ℓ ≠ 0`; it has rank `s ≤ j(Z)`, and nonzero `t_i ∈ K(X)_{ℓ_i}` for a basis `ℓ_i` of `N` give a field `F = K(X)^T(t_1, ..., t_s)` with `trdeg_k F ≤ n(A) + s`. A section on a torus stable affine neighbourhood of `ξ` is a sum of homogeneous sections, and those whose image in `K(Ỹ)` is not zero have weights in `N`, so lie in `F`. Hence `K(Ỹ)` is the fraction field of the image of a subring of `F`, and `n(Z) + j(Z) = trdeg_k K(Ỹ) ≤ n(A) + j(Z)`. -/
theorem n_le : C.frame.n ≤ A.n := by
  classical
  let _ := A.algebraFunctionField
  let _ := C.frame.algebraFunctionField
  set f := C.ν ≫ C.ideal.subschemeι
  set η := genericPoint C.frame.X
  set ξ := f η
  let iR : A.X.presheaf.stalk ξ →+* A.X.functionField := algebraMap _ _
  let ψ : A.X.presheaf.stalk ξ →+* C.frame.X.functionField := (f.stalkMap η).hom
  have hiR : Function.Injective iR := IsFractionRing.injective _ _
  have hgen : ∀ y, @algebraMap _ C.frame.X.functionField _ _
      (stalkFunctionFieldAlgebra C.frame.X η) y = y := fun y => by
    change (C.frame.X.presheaf.stalkSpecializes _).hom y = y
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  -- The lattice `N` and the field `F`.
  set N : Submodule ℤ (Fin A.rank → ℤ) := Submodule.span ℤ
    {ℓ | A.weight ℓ ≠ ⊥ ∧ C.frame.weight (ℓ ∘ Fin.cast C.rank_eq) ≠ ⊥}
  obtain ⟨s, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin A.rank)) N
  have hs : s ≤ C.frame.j := by
    let g : N →ₗ[ℤ] Submodule.span ℤ {ℓ : Fin C.frame.rank → ℤ | C.frame.weight ℓ ≠ ⊥} :=
      ((LinearMap.funLeft ℤ ℤ (Fin.cast C.rank_eq)).comp N.subtype).codRestrict _ fun ℓ =>
        Submodule.span_induction (p := fun ℓ _ => LinearMap.funLeft ℤ ℤ (Fin.cast C.rank_eq) ℓ ∈
          Submodule.span ℤ {ℓ : Fin C.frame.rank → ℤ | C.frame.weight ℓ ≠ ⊥})
          (fun ℓ hℓ => Submodule.subset_span hℓ.2) (by simp) (fun _ _ _ _ h h' => by
            rw [map_add]; exact add_mem h h') (fun a _ _ h => by
            rw [map_zsmul]; exact Submodule.smul_mem _ a h) ℓ.2
    have hg : Function.Injective g := fun ℓ ℓ' h => Subtype.ext
      (LinearMap.funLeft_injective_of_surjective (R := ℤ) (M := ℤ) _ (finCongr C.rank_eq).surjective
        (congrArg Subtype.val h :))
    rw [← Fintype.card_fin s, ← Module.finrank_eq_card_basis b]
    exact LinearMap.finrank_le_finrank_of_injective hg
  have hNA : ∀ ℓ ∈ N, A.weight ℓ ≠ ⊥ := fun ℓ hℓ =>
    A.mem_span_weights_iff.1 (Submodule.span_mono (fun _ h => h.1) hℓ)
  have hex : ∀ i, ∃ a ∈ A.weight (b i), a ≠ 0 := fun i => A.weight_ne_bot_iff.1 (hNA _ (b i).2)
  choose t ht ht0 using hex
  have hspan : ∀ ℓ ∈ N, ℓ ∈ Submodule.span ℤ (Set.range fun i => (b i : Fin A.rank → ℤ)) := by
    intro ℓ h
    rwa [show (Set.range fun i => (b i : Fin A.rank → ℤ)) = N.subtype '' Set.range b by
      rw [← Set.range_comp]; rfl, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  set F := IntermediateField.adjoin A.invariantField (Set.range t)
  have hF : ∀ ℓ ∈ N, ∀ y ∈ A.weight ℓ, y ∈ F := fun ℓ hℓ y hy =>
    A.mem_adjoin_of_mem_weight ht ht0 (hspan ℓ hℓ) hy
  -- `trdeg_k F ≤ n(A) + s`.
  have : IsScalarTower k A.invariantField A.X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul k A.invariantField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
      (algebraMap k A.X.functionField).injective (congrArg Subtype.val h)
  have : FaithfulSMul A.invariantField F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap A.invariantField F).injective
  have hn : Algebra.trdeg k A.invariantField = A.n := by
    refine (Cardinal.cast_toNat_of_lt_aleph0 (lt_of_le_of_lt (trdeg_le_of_injective
      (IsScalarTower.toAlgHom k A.invariantField A.X.functionField) Subtype.val_injective) ?_)).symm
    rw [A.trdeg_eq, ← Nat.cast_add]
    exact Cardinal.natCast_lt_aleph0
  have hFtr : Algebra.trdeg k F ≤ A.n + s := by
    have h := lift_trdeg_add_eq k A.invariantField F
    simp only [Cardinal.lift_id] at h
    rw [← h, hn]
    gcongr
    exact A.trdeg_adjoin_le t
  -- Every section near `ξ` has the image in `K(Ỹ)` of an element of `𝒪_{X,ξ} ∩ F`.
  set U := A.stableOpen ξ
  have hξ : ξ ∈ (U : A.X.Opens) := A.mem_stableOpen ξ
  have hhom : ∀ a : Γ(A.X, U), ∃ d, iR d ∈ F ∧ ψ d = ψ (A.X.presheaf.germ U ξ hξ a) := by
    intro a
    have ha : sectionsToFunctionField U ξ hξ a ∈
        (sectionsToFunctionField U ξ hξ).range.toAddSubgroup := ⟨a, rfl⟩
    rw [A.graded ξ] at ha
    have key : ∃ g d, iR g = sectionsToFunctionField U ξ hξ a ∧ iR d ∈ F ∧ ψ g = ψ d :=
      AddSubgroup.iSup_induction (C := fun y => ∃ g d, iR g = y ∧ iR d ∈ F ∧ ψ g = ψ d) _ ha
        (fun ℓ y hy => by
          obtain ⟨⟨a', rfl⟩, hy⟩ := AddSubgroup.mem_inf.1 hy
          by_cases h0 : ψ (A.X.presheaf.germ U ξ hξ a') = 0
          · exact ⟨_, 0, rfl, by rw [map_zero]; exact zero_mem F, by rw [h0, map_zero]⟩
          refine ⟨_, _, rfl, hF ℓ (Submodule.subset_span ⟨?_, ?_⟩) _ hy, rfl⟩
          · refine A.weight_ne_bot_iff.2 ⟨_, hy, fun h => h0 ?_⟩
            rw [hiR (h.trans (map_zero iR).symm), map_zero]
          · have hw := C.weight_stalkMap η ℓ _ hy
            rw [hgen] at hw
            exact C.frame.weight_ne_bot_iff.2 ⟨_, hw, h0⟩)
        ⟨0, 0, map_zero _, by rw [map_zero]; exact zero_mem F, rfl⟩
        (fun _ _ ⟨g, d, hg, hd, hgd⟩ ⟨g', d', hg', hd', hgd'⟩ =>
          ⟨g + g', d + d', by rw [map_add, hg, hg'], by rw [map_add]; exact add_mem hd hd',
            by rw [map_add, map_add, hgd, hgd']⟩)
    obtain ⟨g, d, hg, hd, hgd⟩ := key
    exact ⟨d, hd, by rw [← hgd, hiR (hg.trans rfl)]⟩
  -- The subring `𝒪_{X,ξ} ∩ F` of `F` and its map to `K(Ỹ)`.
  let s0 : k → Γ(A.X, ⊤) := fun c => A.toBase.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
  have : Nonempty (⊤ : A.X.Opens) := ⟨⟨ξ, trivial⟩⟩
  have hs0 : ∀ c, iR (A.X.presheaf.germ ⊤ ξ trivial (s0 c)) = algebraMap k A.X.functionField c :=
    fun c => (sectionsToFunctionField_apply ⊤ ξ trivial (s0 c)).trans rfl
  let E₁ : Subalgebra k F :=
    { carrier := {x | (x : A.X.functionField) ∈ iR.range}
      mul_mem' := fun hx hy => iR.range.mul_mem hx hy
      one_mem' := iR.range.one_mem
      add_mem' := fun hx hy => iR.range.add_mem hx hy
      zero_mem' := iR.range.zero_mem
      algebraMap_mem' := fun c => ⟨A.X.presheaf.germ ⊤ ξ trivial (s0 c),
        hs0 c⟩ }
  let e := RingEquiv.ofBijective iR.rangeRestrict
    ⟨fun a b h => hiR (congrArg Subtype.val h), iR.rangeRestrict_surjective⟩
  let ρ0 : E₁ →+* C.frame.X.functionField := ψ.comp (e.symm.toRingHom.comp
    { toFun := fun x => ⟨((x : F) : A.X.functionField), x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
  have hρ0 : ∀ g (x : E₁), ((x : F) : A.X.functionField) = iR g → ρ0 x = ψ g := by
    intro g x hx
    show ψ (e.symm _) = ψ g
    congr 1
    exact e.symm_apply_eq.2 (Subtype.ext hx)
  let ρ : E₁ →ₐ[k] C.frame.X.functionField :=
    { ρ0 with
      commutes' := fun c => by
        have hZ : algebraMap k C.frame.X.functionField c =
            C.frame.X.presheaf.germ ⊤ η trivial (f.appTop (s0 c)) := by
          show ((Scheme.ΓSpecIso (.of k)).inv ≫ C.frame.toBase.appTop ≫
            C.frame.X.presheaf.germ ⊤ η trivial).hom c = _
          rw [C.toBase_eq, ← Category.assoc C.ν, Scheme.Hom.comp_appTop]
          rfl
        refine (hρ0 (A.X.presheaf.germ ⊤ ξ trivial (s0 c)) _
          (hs0 c).symm).trans
          ((Scheme.Hom.germ_stalkMap_apply f ⊤ η trivial (s0 c)).trans hZ.symm) }
  -- `K(Ỹ)` is the fraction field of the image of `ρ`.
  let _ : Algebra Γ(A.X, U) (A.X.presheaf.stalk ξ) :=
    TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨ξ, hξ⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk ξ)
      ((A.stableOpen ξ).2.primeIdealOf ⟨ξ, hξ⟩).asIdeal :=
    (A.stableOpen ξ).2.isLocalization_stalk ⟨ξ, hξ⟩
  have hfrac : ∀ z : C.frame.X.functionField, ∃ x y : E₁, z = ρ x / ρ y := by
    intro z
    obtain ⟨r, rfl⟩ := C.stalkMap_genericPoint_surjective z
    obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective
      ((A.stableOpen ξ).2.primeIdealOf ⟨ξ, hξ⟩).asIdeal.primeCompl r
    obtain ⟨ga, hga, hψa⟩ := hhom a
    obtain ⟨gd, hgd, hψd⟩ := hhom d
    have hu : ψ (A.X.presheaf.germ U ξ hξ d) ≠ 0 :=
      ((IsLocalization.map_units (A.X.presheaf.stalk ξ) d).map ψ).ne_zero
    refine ⟨⟨⟨iR ga, hga⟩, ga, rfl⟩, ⟨⟨iR gd, hgd⟩, gd, rfl⟩, ?_⟩
    show _ = ρ0 _ / ρ0 _
    rw [hρ0 ga _ rfl, hρ0 gd _ rfl, hψa, hψd, eq_div_iff hu]
    exact (map_mul ψ _ _).symm.trans (congrArg ψ (IsLocalization.mk'_spec _ a d))
  let E := ρ.range
  have : FaithfulSMul E C.frame.X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have : IsFractionRing E C.frame.X.functionField := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, y, h⟩ := hfrac z
    exact ⟨⟨ρ x, x, rfl⟩, ⟨ρ y, y, rfl⟩, h⟩
  have h : ((C.frame.n + C.frame.j : ℕ) : Cardinal) ≤ ((A.n + C.frame.j : ℕ) : Cardinal) := by
    rw [Nat.cast_add, Nat.cast_add, ← C.frame.trdeg_eq,
      trdeg_eq_of_isFractionRing k E C.frame.X.functionField]
    calc Algebra.trdeg k E ≤ Algebra.trdeg k E₁ :=
          trdeg_le_of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
      _ ≤ Algebra.trdeg k F := trdeg_le_of_injective E₁.val Subtype.val_injective
      _ ≤ A.n + s := hFtr
      _ ≤ A.n + C.frame.j := by gcongr
  have := Nat.cast_le.1 h
  omega

end ClosureFrame

end LinkFrame

end Singularity
