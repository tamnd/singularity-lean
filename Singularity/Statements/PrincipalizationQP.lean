/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Principalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Weak principalization on quasi-projective 4-folds with a projective output

Target T8, issue #686, kernel K1. This file states the kernel K1 in the form of the handbook: Definition 12.7.10, part 1, of Volume 9. Let `U` be a regular quasi-projective 4-fold over the field `k`, and let `I` be an ideal sheaf on `U`. Then there is a projective birational morphism `σ : W → U` with `W` regular, such that `σ` is an isomorphism over the invertible locus of `I` and `I 𝒪_W` is invertible. Theorem 12.7.13 (Step 5) applies this statement to a regular open set of a projective model, and Definition 12.6.1 (`Fund_4`) and Conjecture 12.8.19 (the kernel K2) use projective models. The statements are definitions of propositions. This file does not prove them.

## Main definitions

* `projStructureMap k 𝒜`: the structure morphism `Proj 𝒜 ⟶ Spec k` of a graded `k`-algebra.
* `IsQuasiProjectiveOver k U f`: the scheme `U` over `k` is quasi-projective. It has an immersion over `k` into `Proj 𝒜`, for a graded `k`-algebra `𝒜` of finite type.
* `WeakPrincipalizationFourQP k`: the kernel K1 over the field `k` (Definition 12.7.10, part 1).
* `WeakPrincipalizationFourQPAllFields p`: K1 over each field of characteristic `p`.
* `weakPrincipalizationQP_of_embeddedResolution`: Theorem 12.7.29 of Volume 9 (from Theorem 3.29.11). Over an infinite perfect field, `Emb_3^bd,iso` gives `WeakPrincipalizationFourQP`.

## The choices

Mathlib has no projective morphisms. A proper morphism `σ : W ⟶ U` to a scheme `U` that is quasi-projective over `k` is projective if and only if `W` is quasi-projective over `k` (EGA II, Section 5.5). Thus the statement asks that `σ` is a weak principalization (`IsWeakPrincipalization`, which contains that `σ` is proper) and that `W` is quasi-projective over `k`. So `σ` is projective, as Definition 12.7.10 asks.

A scheme is quasi-projective over `k` if it has an immersion over `k` into `Proj 𝒜`, where `𝒜` is an ℕ-graded `k`-algebra of finite type. Then `Proj 𝒜` is projective over the affine scheme `Spec 𝒜_0` of finite type over `k`. Conversely, a closed subscheme of `P^n_k` is `Proj` of a graded quotient of `k[x_0, ..., x_n]`. So this is the usual definition.

The dimension is `topologicalKrullDim U = 4`, as in the 4-folds of the handbook. The statement `WeakPrincipalizationFour` of `Singularity/Statements/Principalization.lean` takes each separated scheme `U` of finite type over `k` of dimension at most 4, and asks only for a proper morphism `σ`. So the two statements are not comparable: `WeakPrincipalizationFour` has a stronger input clause and a weaker output clause. The proof of Theorem 12.7.29 uses that `U` is quasi-projective (Lemma 12.7.23: the theorems of Serre and Bertini), so it gives `WeakPrincipalizationFourQP` and not `WeakPrincipalizationFour`.

Definition 12.7.10 asks that `σ` is an isomorphism over `U \ V(I')`, where `I = 𝒪_U(-D) I'` with `V(I')` of codimension at least 2. On a regular scheme this open set is the invertible locus of `I` (Lemma 12.7.9), as in `IsWeakPrincipalization`.

## References

* The handbook, Volume 9, Section 12.7: Lemmas 12.7.6, 12.7.7 and 12.7.9, Definition 12.7.10, Theorem 12.7.13, Lemma 12.7.23 and Theorem 12.7.29.
* The handbook, Volume 9, Definition 12.6.1 (`Fund_4`) and Conjecture 12.8.19 (the kernel K2).
* The handbook, Volume 9, Section 3.29, and research note 85, Definition 85.1 (`Princ_4^w`).
* [EGA II] A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), Section 5.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Proj

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- The structure morphism `Proj 𝒜 ⟶ Spec k` of an ℕ-graded `k`-algebra `𝒜`: the structure morphism `Proj 𝒜 ⟶ Spec 𝒜_0`, followed by the morphism `Spec 𝒜_0 ⟶ Spec k` of the algebra map `k → 𝒜_0`. -/
noncomputable def projStructureMap (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] :
    Proj 𝒜 ⟶ Spec (.of k) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))

end Proj

section Field

variable (k : Type u) [Field k]

/-- The scheme `U` with the morphism `f : U ⟶ Spec k` is quasi-projective over `k`: there is an ℕ-graded `k`-algebra `𝒜` of finite type and an immersion `i : U ⟶ Proj 𝒜` over `k`. -/
def IsQuasiProjectiveOver (U : Scheme.{u}) (f : U ⟶ Spec (.of k)) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (𝒜 : ℕ → Submodule k A)
    (_ : GradedAlgebra 𝒜) (i : U ⟶ Proj 𝒜),
    Algebra.FiniteType k A ∧ IsImmersion i ∧ i ≫ projStructureMap k 𝒜 = f

/-- **The kernel K1, Definition 12.7.10, part 1, of Volume 9, over the field `k`.** Let `U` be a regular scheme of dimension 4, separated and of finite type over `k`, that is quasi-projective over `k`, and let `I` be an ideal sheaf on `U` whose zero locus contains no open set of `U`. Then `I` has a weak principalization `σ : W ⟶ U` (`IsWeakPrincipalization`) such that `W` is quasi-projective over `k`. Then `σ` is projective, because it is proper. This statement is open. -/
def WeakPrincipalizationFourQP : Prop :=
  ∀ (U : Scheme.{u}) (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f], IsQuasiProjectiveOver k U f → IsRegularScheme U →
    topologicalKrullDim U = 4 → ∀ I : U.IdealSheafData, interior (I.support : Set U) = ∅ →
      ∃ (W : Scheme.{u}) (σ : W ⟶ U),
        IsWeakPrincipalization I σ ∧ IsQuasiProjectiveOver k W (σ ≫ f)

end Field

/-- The kernel K1 (`WeakPrincipalizationFourQP`) over each field of characteristic `p`. The handbook states K1 over algebraically closed fields. Over the other fields this is a new open statement. -/
def WeakPrincipalizationFourQPAllFields (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], WeakPrincipalizationFourQP k

/-- Theorem 12.7.29 of Volume 9 (from Theorem 3.29.11 and Theorem 95.8 of research note 95), with the projective output: let `k` be an infinite perfect field. Then `Emb_3^bd,iso` over `k` implies `WeakPrincipalizationFourQP k`.

The proof gives a composite of blowups of the quasi-projective scheme `U`, and this is a projective morphism. It uses the theorem of Cossart, Jannsen and Saito, a theorem of Bertini, the theorem of Serre on globally generated sheaves (Lemma 12.7.23) and a combinatorial lemma on monomial ideals (Lemma 95.6). This file does not prove the statement. -/
def weakPrincipalizationQP_of_embeddedResolution : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] [PerfectField k],
    EmbeddedResolutionThreefoldBoundaryIso k → WeakPrincipalizationFourQP k

end Singularity
