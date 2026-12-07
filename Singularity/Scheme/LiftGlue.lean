/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Local lifts glue to a lift

Let `ν : X' ⟶ X` and `g : T ⟶ X` be morphisms of schemes. Suppose that each point of `T` has an open neighbourhood `W` such that `W ⟶ T ⟶ X` lifts along `ν`, and that lifts along `ν` over open subschemes of `T` are unique. Then `g` itself lifts along `ν`. The open sets `W` cover `T`, the local lifts agree on the overlaps by the uniqueness, and they glue (`AlgebraicGeometry.Scheme.Cover.glueMorphisms`).

## Main results

* `Singularity.exists_lift_of_forall_exists_lift`: local lifts along `ν` that are unique on open subschemes glue to a lift of `g`.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

variable {X X' T : Scheme.{u}}

/-- Let `ν : X' ⟶ X` and `g : T ⟶ X` be morphisms. Assume that for each open immersion `k : S ⟶ T` there is at most one `f : S ⟶ X'` with `f ≫ ν = k ≫ g`, and that each point of `T` has an open neighbourhood `W` with a lift `f : W ⟶ X'` of `W ⟶ T ⟶ X`. Then there is `f : T ⟶ X'` with `f ≫ ν = g`. The local lifts glue over the open cover by the sets `W`. -/
theorem exists_lift_of_forall_exists_lift (ν : X' ⟶ X) (g : T ⟶ X)
    (huniq : ∀ (S : Scheme.{u}) (k : S ⟶ T) [IsOpenImmersion k] (f₁ f₂ : S ⟶ X'),
      f₁ ≫ ν = k ≫ g → f₂ ≫ ν = k ≫ g → f₁ = f₂)
    (hloc : ∀ t : T, ∃ W : T.Opens, t ∈ W ∧ ∃ f : W.toScheme ⟶ X', f ≫ ν = W.ι ≫ g) :
    ∃ f : T ⟶ X', f ≫ ν = g := by
  choose W hW f hf using hloc
  let 𝒰 := T.openCoverOfIsOpenCover W
    (eq_top_iff.2 fun t _ => TopologicalSpace.Opens.mem_iSup.2 ⟨t, hW t⟩)
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ x : 𝒰.I₀, 𝒰.X x ⟶ X', ∀ x, φ x ≫ ν = 𝒰.f x ≫ g := ⟨f, hf⟩
  refine ⟨𝒰.glueMorphisms φ fun x y =>
    huniq _ (pullback.fst (𝒰.f x) (𝒰.f y) ≫ 𝒰.f x) _ _ ?_ ?_, ?_⟩
  · rw [Category.assoc, hφ, Category.assoc]
  · rw [Category.assoc, hφ, Category.assoc, pullback.condition_assoc]
  · refine Scheme.Cover.hom_ext 𝒰 _ _ fun x => ?_
    rw [Scheme.Cover.ι_glueMorphisms_assoc, hφ]

end Singularity
