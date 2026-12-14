/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Blowup
import Singularity.Algebra.ExcellenceCores

/-!
# Sequences of blowups and the two theorems of Cossart, Jannsen and Saito

This file states two published theorems of Cossart, Jannsen and Saito [CJS20] as named propositions, in the form that Section 12.18 of Volume 9 of the handbook uses them.

* `EmbeddedResolutionDimTwo` is Hypothesis 12.18.70, [CJS20, Theorem 0.2 and the paragraph after it]: embedded resolution of a reduced closed subscheme of dimension at most 2 of a regular excellent Noetherian scheme, by a finite sequence of blowups along regular centers in the singular locus of the strict transforms.
* `EmbeddedResolutionWithBoundaryDimTwo` is Hypothesis 12.18.86, [CJS20, Theorem 0.3], in the precise form of [CJS20, Theorem 5.9]: the same, with a boundary. The centers are regular and lie in the strict transforms, not necessarily in their singular loci, and at the end the strict transform meets the complete transform of the boundary transversally.

They are definitions of propositions, not axioms. The library does not prove them. Target T8 (issue #686) uses them through the results of Section 12.18 on `LU^reg` in rank 2.

The statement `Singularity.EmbeddedResolutionSurface` of `Singularity/Statements/Embedded.lean` is a weaker form of Hypothesis 12.18.70. It asks for one proper morphism over a field, not for a sequence of blowups, so it does not give the centers that the proofs of Section 12.18 use. It stays as it is.

## Main definitions

* `IsExcellentScheme Z`: the ring of sections of each affine open of `Z` is excellent (`Singularity.Algebra.IsExcellent`, Definition 5.2.7 of Volume 1).
* `completeTransform B D b`: the complete transform of a boundary `B` under the blowup `b` along `D`.
* `IsBlowupSequence X C π X' B'`: `π` is a composite of finitely many blowups whose centers satisfy the condition `C`, `X'` is the strict transform of `X`, and `B'` is the complete transform of the empty boundary.
* `EmbeddedResolutionDimTwo`: Hypothesis 12.18.70.
* `EmbeddedResolutionWithBoundaryDimTwo`: Hypothesis 12.18.86.

## The choices

The blowup `IsBlowup`, the invertible inverse image, the open complement `supportCompl` and the singular locus `singularLocusIn` of a closed subscheme are in `Singularity/Statements/Blowup.lean`, with the reasons for their form. A blowup is projective, so proper, but the library does not prove that a morphism with the universal property is proper. So both statements ask for the properness of the composite explicitly, as the handbook does.

The strict transform is `Singularity.strictTransform` of `Singularity/Statements/Embedded.lean`, with the open complement of the center: the reduced closed subscheme on the closure of the preimage of `X \ D`. For a reduced `X` this is the strict transform of [Stacks, Tag 080D]. The complete transform of a boundary is also stated with the reduced structure, as the union of the strict transform and the preimage of the center. In Hypothesis 12.18.86 the boundary at the end is a divisor with simple normal crossings, which is reduced, so this is the right structure.

The sequence of blowups is an inductive predicate, not a list, because the schemes of the sequence have different types. Each step records the center `D`, and a proof by induction on the sequence can use the centers.

A regular center is a center `D` whose closed subscheme is a regular scheme. This forces `D` to be reduced. The inclusion `D_i ⊆ X_i` of Hypothesis 12.18.86 is the inclusion `X_i ≤ D_i` of ideal sheaves.

Item 4 of Hypothesis 12.18.86 asks for `r ≥ 1` in the local equations `X_m = V(z_1, ..., z_r)`. The statement here uses `Singularity.HasNormalCrossings`, which allows `r = 0`. With `r ≥ 1` the statement would be false when `X` contains an irreducible component of `Z`, for example `X = Z` for a regular surface `Z`: at the generic point of `Z` the local ring is a field, and no regular system of parameters has a member. When `X` contains no component of `Z`, the two forms agree.

The isomorphism over `U \ Sing Y` of Hypothesis 12.18.70 is stated with an open set `O` that contains `U \ Sing Y`. The singular locus of a reduced excellent scheme is closed, so this is the same.

## References

* [CJS20] V. Cossart, U. Jannsen and S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, 2020, Theorems 0.2, 0.3 and 5.9. arXiv:0905.2191v2.
* The handbook, Volume 9, Hypotheses 12.18.70 and 12.18.86. Volume 1, Definition 5.2.7.
* [Sta] The Stacks project authors, *The Stacks project*, Tags 0806 and 080D.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

/-! ### Excellent schemes and blowups -/

section Blowup

variable {X : Scheme.{u}}

/-- The scheme `Z` is excellent: the ring of sections of each affine open of `Z` is an excellent ring (`Singularity.Algebra.IsExcellent`, Definition 5.2.7 of Volume 1). An excellent ring is Noetherian, so `Z` is locally Noetherian. -/
def IsExcellentScheme (Z : Scheme.{u}) : Prop :=
  ∀ U : Z.affineOpens, Algebra.IsExcellent Γ(Z, U.1)

/-- The complete transform of the boundary `B` under the blowup `b : W' ⟶ W` along `D`: the reduced closed subscheme of `W'` on the union of the strict transform of `B` (the closure of the preimage of `B \ D`) and the preimage of `D`, the exceptional divisor. -/
noncomputable def completeTransform {W W' : Scheme.{u}} (B D : W.IdealSheafData) (b : W' ⟶ W) :
    W'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨closure (b.base ⁻¹' ((B.support : Set W) \ (D.support : Set W))) ∪
        b.base ⁻¹' (D.support : Set W),
      isClosed_closure.union (D.support.isClosed.preimage b.continuous)⟩

end Blowup

/-! ### Sequences of blowups -/

/-- `π : W ⟶ Z` is a composite of a finite sequence of blowups `Z_m ⟶ ... ⟶ Z_0 = Z`, starting from the closed subscheme `X` of `Z` and the empty boundary. The center `D_j` of the blowup `Z_{j+1} ⟶ Z_j` satisfies `C Z_j X_j D_j`, where `X_j` is the strict transform of `X` on `Z_j`. The closed subscheme `X'` is the strict transform `X_m` of `X` on `W = Z_m`, and `B'` is the complete transform `B_m` of the empty boundary `B_0`, the union of the preimages of the exceptional divisors.

* `refl`: the empty sequence, with `X_0 = X` and `B_0 = ∅` (the unit ideal sheaf).
* `blowup`: one more blowup `b : W' ⟶ W` along a center `D` that satisfies `C`. Then `X_{j+1}` is the strict transform of `X_j` (`Singularity.strictTransform` with the complement of `D`), and `B_{j+1}` is the complete transform of `B_j` (`completeTransform`). -/
inductive IsBlowupSequence {Z : Scheme.{u}} (X : Z.IdealSheafData)
    (C : (W : Scheme.{u}) → W.IdealSheafData → W.IdealSheafData → Prop) :
    {W : Scheme.{u}} → (W ⟶ Z) → W.IdealSheafData → W.IdealSheafData → Prop
  | refl : IsBlowupSequence X C (𝟙 Z) X ⊤
  | blowup {W W' : Scheme.{u}} {π : W ⟶ Z} {X' B' : W.IdealSheafData}
      (h : IsBlowupSequence X C π X' B') (D : W.IdealSheafData) (hD : C W X' D)
      (b : W' ⟶ W) (hb : IsBlowup b D) :
      IsBlowupSequence X C (b ≫ π) (strictTransform X' b (supportCompl D))
        (completeTransform B' D b)

/-! ### The two theorems of Cossart, Jannsen and Saito -/

/-- **Embedded resolution of surfaces** (Hypothesis 12.18.70 of Volume 9, [CJS20, Theorem 0.2 and the paragraph after it]). Let `U` be a regular excellent Noetherian scheme, and let `Y` be a reduced closed subscheme of `U` of dimension at most 2. Then there is a finite sequence of blowups `U_m ⟶ ... ⟶ U_0 = U` (`IsBlowupSequence`) with these properties. Put `Y_0 = Y`.

1. `U_{j+1}` is the blowup of `U_j` along `D_j`, and `Y_{j+1}` is the strict transform of `Y_j`.
2. Each `D_j` is regular, and `D_j ⊆ Sing Y_j`.
3. Each `U_j` is regular, and `Y_m` is regular.
4. The composite `π : U_m ⟶ U` is proper and surjective, and it is an isomorphism over an open set that contains `U \ Sing Y`.

This is a published theorem. It is a definition of a proposition, not an axiom, and the library does not prove it. The bound on the dimension is on `Y` only. `Singularity.EmbeddedResolutionSurface` is a weaker form, with one proper morphism and no centers. -/
def EmbeddedResolutionDimTwo : Prop :=
  ∀ (U : Scheme.{u}) [IsNoetherian U], IsExcellentScheme U → IsRegularScheme U →
    ∀ Y : U.IdealSheafData, IsReduced Y.subscheme → topologicalKrullDim Y.subscheme ≤ 2 →
      ∃ (W : Scheme.{u}) (π : W ⟶ U) (Y' B' : W.IdealSheafData),
        IsBlowupSequence Y (fun V Yv D => IsRegularScheme V ∧ IsRegularScheme D.subscheme ∧
          (D.support : Set V) ⊆ singularLocusIn Yv) π Y' B' ∧
        IsRegularScheme W ∧ IsRegularScheme Y'.subscheme ∧ IsProper π ∧ Surjective π ∧
        ∃ O : U.Opens, (singularLocusIn Y)ᶜ ⊆ O ∧ IsIso (π ∣_ O)

/-- **Embedded resolution of surfaces with a boundary** (Hypothesis 12.18.86 of Volume 9, [CJS20, Theorem 0.3], in the form of [CJS20, Theorem 5.9]). Let `Z` be a regular excellent Noetherian scheme, and let `X` be a reduced closed subscheme of `Z` of dimension at most 2. Then there is a finite sequence of blowups `Z_m ⟶ ... ⟶ Z_0 = Z` (`IsBlowupSequence`) with these properties. Put `X_0 = X` and `B_0 = ∅`.

1. `Z_{i+1}` is the blowup of `Z_i` along `D_i`, `X_{i+1}` is the strict transform of `X_i`, and `B_{i+1}` is the complete transform of `B_i`: the union of the strict transform of `B_i` and the exceptional divisor.
2. Each `D_i` is regular, and `D_i ⊆ X_i`.
3. Each `Z_i` is regular. `X_m` is regular, and `B_m` is a divisor with simple normal crossings on `Z_m` (`IsSncDivisor`).
4. `X_m` and `B_m` meet transversally (`HasNormalCrossings`): at each point `z` of `X_m` there is a regular system of parameters of `𝒪_{Z_m,z}` such that some of its members generate the ideal of `X_m` and the product of some others generates the ideal of `B_m`.
5. For the composite `π : Z_m ⟶ Z`, the preimage of `X` is `X_m ∪ B_m` as a set, and `π` is an isomorphism over `Z \ X`.

The handbook asks for `r ≥ 1` members in item 4. This statement allows none, because with `r ≥ 1` it would fail when `X` contains a component of `Z` (see the module docstring). The centers need not lie in the singular locus of `X_i`: they lie outside the strongly `B_i`-regular locus [CJS20, Theorem 5.9(a)]. The statement asks for properness of `π`, which holds because each blowup is projective. This is a published theorem. It is a definition of a proposition, not an axiom, and the library does not prove it. -/
def EmbeddedResolutionWithBoundaryDimTwo : Prop :=
  ∀ (Z : Scheme.{u}) [IsNoetherian Z], IsExcellentScheme Z → IsRegularScheme Z →
    ∀ X : Z.IdealSheafData, IsReduced X.subscheme → topologicalKrullDim X.subscheme ≤ 2 →
      ∃ (W : Scheme.{u}) (π : W ⟶ Z) (X' B' : W.IdealSheafData),
        IsBlowupSequence X (fun V Xv D => IsRegularScheme V ∧ IsRegularScheme D.subscheme ∧
          Xv ≤ D) π X' B' ∧
        IsRegularScheme W ∧ IsRegularScheme X'.subscheme ∧ IsSncDivisor B' ∧
        HasNormalCrossings X' B' ∧ IsProper π ∧
        π.base ⁻¹' (X.support : Set Z) = (X'.support : Set W) ∪ (B'.support : Set W) ∧
        IsIso (π ∣_ supportCompl X)

end Singularity
