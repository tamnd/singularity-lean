/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedPair
import Singularity.Scheme.Dimension
import Singularity.Statements.Control

/-!
# Closure frames

Definition 11.4.8 of Volume 10 of the handbook. Let `A = (X, π, c)` be a link frame and `Y ⊊ X` a `T`-stable integral closed subset that meets `V(π)`, with normalization `ν : Ỹ ⟶ Y`. A closure frame of `A` along `Y` is a link frame `Z = (Ỹ, π_Z, c_Z)` on which the torus acts through its action on `Y`, whose boundary contains `ν⁻¹ V(π)` if `Y ⊄ V(π)`, and whose flows are induced by flows `θ_i` of `c` that preserve the local rings `𝒪_{X,y}` for `y ∈ Y` and leave `Y` invariant, with radii at most `Λ_i`. This file states the definition and proves the part `n(Z) + j(Z) < n(A) + j(A)` of Proposition 11.2.3(2) for it.

## The choices

`LinkFrame.ClosureFrame A` records `Y` as an ideal sheaf `I` of `X` whose closed subscheme is integral, invariant under the torus (`LinkFrame.IsInvariant`), with support not all of `X` and meeting the support of `π`, together with the frame `Z`, a normalization `ν : Ỹ ⟶ V(I)` (`Singularity.IsNormalization`) and the structure morphism of `Ỹ` through `X`.

1. The torus of `Z` is the torus of `A`: the ranks agree, and a germ of `X` at the image of a point `z ∈ Ỹ` that is homogeneous of weight `ℓ` in `K(X)` has image in `K(Ỹ)` homogeneous of weight `ℓ`. The action need not be faithful, and the definition does not ask that every weight of `Z` comes from this.
2. The boundary condition: if the support of `I` is not contained in the support of `π`, the support of `π_Z` contains the inverse image of that of `π`. That `π_Z` is invariant and invertible and that `Ỹ` is regular off its support are fields of `Z` as a link frame.
3. The flows of `Z` are indexed by `Fin r(Z)` and assigned flows `θ_{i'}` of `A` with `Λ_Z,i ≤ Λ_{i'}`. That `θ_{i'}` preserves `𝒪_{X,y}` and induces the flow of `Z` is stated at the points `z` of `Ỹ`, with `y` the image of `z` in `X`: every germ `g ∈ 𝒪_{X,y}` has `θ_{i',m}(g) = h` for a germ `h ∈ 𝒪_{X,y}`, and the coefficient of degree `m` of the flow of `Z` at the image of `g` in `𝒪_{Ỹ,z}` is the image of `h`. Since `ν` is finite and birational it is surjective, so every `y ∈ Y` is such an image. Invariance of `Y` follows: a germ `g` of `I` maps to `0` in `𝒪_{Ỹ,z}`, so `h` maps to `0`, and since `𝒪_{Y,y}` injects into `𝒪_{Ỹ,z}` the germ `h` lies in `I`. The definition does not state it again.

The book says that `n(Z)` and `j(Z)` are computed from `k(Y)`; here they are the invariants of the frame `Z`. That every closure frame has `n(Z) ≤ n(A)`, the first part of Proposition 11.2.3(2), and whether some closure frame along `Y` has `m(Z) ≤ m(A)` (so lies in `B_cl(A)`) are not proved here. Question 11.4.9 stays the hypothesis `LinkFrame.FrameSystem.Closure` of Statement P.

## The proof

`dim X = trdeg_k K(X) = n(A) + j(A)` (`topologicalKrullDim_eq_toENat_trdeg` and Lemma 11.1.2(4), `LinkFrame.trdeg_eq`), and the same holds for `Z`. The normalization is an isomorphism over a dense open subset of `Y`, so `dim Ỹ ≤ dim Y` (`topologicalKrullDim_le_of_isIso_restrict`). The closed subset `Y` is irreducible and not all of the irreducible space `X`, so `dim Y + 1 ≤ dim X`: the closed embedding maps chains of irreducible closed subsets of `Y` to chains below `Y` in `X`, and `Y < X` extends each of them.

## Main definitions

* `Singularity.LinkFrame.ClosureFrame`: a closure frame of `A` (Definition 11.4.8).

## Main results

* `Singularity.topologicalKrullDim_add_one_le_of_isClosedEmbedding`: a closed embedding of an irreducible space into an irreducible space that is not surjective raises the dimension by at least one.
* `Singularity.LinkFrame.topologicalKrullDim_eq`: `dim X = n(A) + j(A)`.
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

end ClosureFrame

end LinkFrame

end Singularity
