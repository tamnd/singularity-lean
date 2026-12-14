/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.Targets
import Singularity.General.G3Known.KnownInputs
import Singularity.Statements.PrincipalizationQP
import Singularity.Scheme.BlowupSequence
import Singularity.Algebra.QuadraticFactorization
import Singularity.Valuation.T8ModelSchemeNormal

/-!
# The projective step and the projective induction

This file is issue G8-21 (#1323) of milestone "G8. Patching". It states the projective form `H(p, n)` of resolution (note 45, Definition 1.1), the projective step `PatchStep^pr(p, n)` (note 45, Corollary 8.2) and the per-field statements of note 45, Section 1.3. It proves the projective induction of note 45, Corollary 8.3: the projective steps in the dimensions `4 ≤ m ≤ N` give `PatchInDim p n` for each `n ≤ N`.

* Target: G8 (nodes G8.10 and G8.11 of note 45, Section 10).
* Status: the induction (Corollary 8.3) is proved in Lean, from named hypotheses. The two-dimensional factorization theorem of Abhyankar ([CP19, Proposition 4.2], F6) is proved in Lean. Strong principalization in dimension 3 ([CP19, Proposition 4.4], F7) and resolution of surfaces ([Lip78], F8) are cited. Theorems 3.1, 6.1, 6.2 and 7.1 of note 45 are stated as named propositions. Theorems 3.1, 6.1 and 6.2 are proved in note 45 and not in Lean. Theorem 7.1 is proved in Lean in `Singularity.General.G8Patching.HImpliesRes`, from one cited standard fact (`Singularity.General.G8Patching.ExtensionOfModification`). `PatchStepProjInDim p n` is open for each `n ≥ 4`.
* Source: note 45 (G8 projective induction), Sections 1, 3, 6, 7, 8 and 11; tracking issue #1239.

## Main definitions

* `ProjectiveResolutionInDimOver k n`, `ProjectiveResolutionInDim p n`: the statements `H_n(K)` and `H(p, n)` of note 45, Definition 1.1.
* `ResolutionInDimOver k n`, `LocalUniformizationInDimOver k n`: the statements `Res_n(K)` and `LU(n)(K)` of note 45, Definitions 1.2 and 1.3, over one field.
* `IsProjectiveBirational f π`: `π` is a projective birational morphism of integral schemes over `k` (note 45, Section 1.1).
* `RelResInput k n`, `RelResInput.IsRepair`, `RelResClosed k n`: inputs, repairs and the statement `RelRes_{n,closed}(K)` of note 45, Definition 1.4.
* `IsoProj k n`: the statement `ISO^pr_n(K)` of note 45, Definition 1.5.
* `AbhyankarTwoDimFactorization` (F6), `StrongPrincipalizationThree` (F7), `LipmanSurfaces` (F8): the inputs from the literature, and `ProjectiveInputsThree`, the structure of these inputs.
* `resolution_of_projectiveResolution`, `relResClosed_three`, `isoPr_three`, `h_three_iff_lu_three`: Theorems 7.1, 3.1, 6.1 and 6.2 of note 45, as named propositions.
* `PatchStepProjInDim p n`: the projective step `PatchStep^pr(p, n)` of note 45, Corollary 8.2.

## Main results

* `abhyankarTwoDimFactorization`: F6 holds. The proof uses `Singularity.Algebra.exists_regular_quadraticTransform_chain`.
* `projectiveResolutionInDim_mono`: `H(p, n)` gives `H(p, m)` for each `m ≤ n`.
* `resolutionInDim_of_projectiveResolutionInDim`: Theorem 7.1 gives `H(p, n) → Res(p, n)`.
* `patchInDim_of_patchStepProj`: the form R2 of note 45, Section 11. With Theorem 7.1 and `H(p, 3)`, the projective steps in the dimensions `4 ≤ n ≤ N` give `PatchInDim p n` for each `n ≤ N`.
* `projectiveResolutionInDim_le_three`: with the inputs and Theorem 6.2, local uniformization up to `n ≤ 3` gives `H(p, n)`.
* `patchInDim_of_patchStepProj_inputs`: note 45, Corollary 8.3. With the inputs, Theorem 6.2 and Theorem 7.1, the projective steps in the dimensions `4 ≤ n ≤ N` give `PatchInDim p n` for each `n ≤ N`.
* `patchInDim_le_three`: `PatchInDim p n` for each `n ≤ 3`, from the same hypotheses (note 45, the paragraph after Corollary 8.3).
* `g8_of_patchStepProj`: the same hypotheses and the projective step in each dimension `n ≥ 4` give `Singularity.General.G8`.
* `projectiveResolutionInDim_three`, `KnownInputs.projectiveResolutionInDim_three`: with the named cited statement `Singularity.localUniformization_three` (from [CP19, Theorem 1.1(i)]; the field `luThree` of `Singularity.General.KnownInputs`), `H(p, 3)` holds for each prime `p` (note 45, Corollary 6.3). The published proof of [CP19, Theorem 1.1(i)] depends on the sketch in [CP19, Proposition 4.6, Step 4] (referee report 45a).

## What is proved and what is assumed

The Lean proofs are the induction of Corollary 8.3, the monotonicity of `H(p, n)` in `n`, and F6. These hypotheses are assumed:

1. F7, [CP19, Proposition 4.4]: the field `strongPrincipalization` of `ProjectiveInputsThree`. Cited.
2. F8, [Lip78]: the field `lipman` of `ProjectiveInputsThree`, in the form "`H_2(K)` for each field `K`" that note 45, F8 derives from it. Cited.
3. Theorem 7.1 of note 45 (`resolution_of_projectiveResolution`). Proved in note 45. It is proved in Lean in `Singularity.General.G8Patching.HImpliesRes` (`resolution_of_projectiveResolution_of_standard`) from the cited standard fact `ExtensionOfModification`: a modification of an open subset that is an isomorphism over a regular open set extends to the whole variety. The proof of that fact needs the blowup form of projective birational morphisms (F1), the gluing of ideals (F3) and the extension of coherent ideals. These are not in Mathlib or in the repository. The file `HImpliesRes` also has the results of this file with `ExtensionOfModification` in place of Theorem 7.1.
4. Theorem 6.2 of note 45 (`h_three_iff_lu_three`), from F6, F7 and F8. Proved in note 45. Its proof needs note 31, Theorem 3.2 (F9) and Theorem 6.1 of note 45.

Theorems 3.1 and 6.1 of note 45 (`relResClosed_three`, `isoPr_three`) are stated and not used. Corollary 8.3 does not use [CP19, Theorem 1.1]. Only `projectiveResolutionInDim_three` (Corollary 6.3) uses it, through the hypothesis `Singularity.localUniformization_three`. Each named proposition is a definition of a proposition, not an axiom.

## Comparison with note 45

* Note 45 states `H_n(K)` for integral quasi-projective varieties. `ProjectiveResolutionInDimOver k n` takes each `X` with `IsVariety X f` (reduced, possibly reducible) as in the sketch R1 of note 45, Section 11. Note 45, Definition 1.1 says that the reducible case follows (Theorem 7.1, Step 1).
* "Projective" is the Lean form of `Singularity.WeakPrincipalizationFourQP`: the morphism is proper and its source is quasi-projective over `k` (`Singularity.IsQuasiProjectiveOver`). Over a quasi-projective target this is a projective morphism [EGA II, 5.5.5].
* A morphism `π : Y ⟶ X` of integral schemes is birational when it is an isomorphism over a nonempty open subset of `X`. This is the convention of `Singularity.T8ReductionSpine.RelPrincInput`.
* Note 45, Definition 1.3 and `Singularity.LocalUniformizationInDim` are equivalent. The Lean form also asks that the model `A` has fraction field `K` (`Singularity.IsAffineModel`). Definition 1.3 applied to `s` together with finitely many generators of `K/k` in `V` gives such a model. `Singularity.T0Statements.PatchInDim p n` is `(∀ m ≤ n, LU(p, m)) → Res(p, n)`, the form that Corollary 8.3 uses.
* For a nonzero ideal sheaf on an integral scheme, "locally principal" and "invertible" (`Singularity.IsInvertibleAt`, generated by one nonzerodivisor) agree. `StrongPrincipalizationThree` uses `IsInvertibleAt`.

## References

* [Abh56] S. S. Abhyankar, *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956) 321-348, Theorem 3.
* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019) 268-535, arXiv:1412.0868, Propositions 4.2 and 4.4, Theorem 1.1.
* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. 107 (1978) 151-207.
* [Stacks] The Stacks project authors, *The Stacks project*, Tags 0C4P and 087S.
* [EGA II] A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), Section 5.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.General.G8Patching

open T0Statements

/-! ### The statements over one field -/

section Field

variable (k : Type u) [Field k]

/-- **The statement `H_n(K)` of note 45, Definition 1.1, over the field `k`.** Each variety `X` over `k` (`IsVariety`: reduced, separated, of finite type) that is quasi-projective over `k` and has dimension at most `n` has a resolution `π : Y ⟶ X` (`Singularity.IsResolution`) such that `Y` is quasi-projective over `k`. Then `Y` is regular and `π` is an isomorphism over the regular locus of `X`. The morphism `π` is projective because it is proper, `Y` is quasi-projective over `k` and `X` is quasi-projective over `k` [EGA II, 5.5.5]. For integral `X`, `π` is birational, because the regular locus of `X` is a nonempty open set: it contains the generic point, where the local ring is a field. This is a definition of a proposition, not an axiom. -/
def ProjectiveResolutionInDimOver (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
    IsQuasiProjectiveOver k X f → topologicalKrullDim X ≤ n →
      ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π ∧ IsQuasiProjectiveOver k Y (π ≫ f)

/-- **The statement `Res_n(K)` of note 45, Definition 1.2.** It is `Singularity.ResolutionInDim` over the field `k`: each variety over `k` of dimension at most `n` has a resolution. This is a definition of a proposition, not an axiom. -/
def ResolutionInDimOver (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
    topologicalKrullDim X ≤ n → ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π

/-- **The statement `LU(n)(K)` of note 45, Definition 1.3.** It is `Singularity.LocalUniformizationInDim` over the field `k`: each valuation of a function field of transcendence degree `n` over `k` has local uniformization. This is a definition of a proposition, not an axiom. -/
def LocalUniformizationInDimOver (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K = n →
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K], HasLocalUniformization k V

variable {k}

/-- **A projective birational morphism over `k`** (note 45, Section 1.1). Let `f : X ⟶ Spec k` be the structure morphism. The morphism `π : Y ⟶ X` is projective and birational with `Y` integral: `π` is proper, `Y` is quasi-projective over `k`, and `π` is an isomorphism over a nonempty open subset of `X`. In each use in this file `X` is quasi-projective over `k`. Only then do "proper" and "quasi-projective source" give "projective" [EGA II, 5.5.5]. -/
structure IsProjectiveBirational {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (π : Y ⟶ X) :
    Prop where
  integral : AlgebraicGeometry.IsIntegral Y
  proper : IsProper π
  quasiProjective : IsQuasiProjectiveOver k Y (π ≫ f)
  birational : ∃ O : X.Opens, (O : Set X).Nonempty ∧ IsIso (π ∣_ O)

variable (k)

/-- **An input in dimension `n` over `k`** (note 45, Definition 1.4, from note 35, Definition 1.5(1)). It is a triple `(U, T, σ : Y ⟶ U)`: `U` is a regular integral variety of dimension `n` that is quasi-projective over `k`, `T` is a finite set of closed points of `U`, `Y` is integral and normal, `σ` is projective and birational, and `Y` is regular at each point outside `σ⁻¹(T)`. -/
structure RelResInput (n : ℕ) where
  /-- The regular variety `U`. -/
  U : Scheme.{u}
  /-- The structure morphism of `U`. -/
  f : U ⟶ Spec (.of k)
  [variety : IsVariety U f]
  integral : AlgebraicGeometry.IsIntegral U
  regular : IsRegularScheme U
  quasiProjective : IsQuasiProjectiveOver k U f
  dim_eq : topologicalKrullDim U = n
  /-- The finite set `T` of closed points. -/
  T : Set U
  finite_T : T.Finite
  isClosed_T : ∀ t ∈ T, IsClosed ({t} : Set U)
  /-- The normal scheme `Y`. -/
  Y : Scheme.{u}
  /-- The projective birational morphism `σ : Y ⟶ U`. -/
  σ : Y ⟶ U
  normal : T8ModelSchemeNormal.IsNormalScheme Y
  projectiveBirational : IsProjectiveBirational f σ
  regular_off : ∀ y : Y, σ.base y ∉ T → IsRegularLocalRing (Y.presheaf.stalk y)

variable {k}

/-- **A repair of an input** (note 45, Definition 1.4). The morphism `g : Y' ⟶ Y` is projective and birational, `Y'` is regular, and `g` is an isomorphism over `Y \ σ⁻¹(T)`. -/
structure RelResInput.IsRepair {n : ℕ} (D : RelResInput k n) {Y' : Scheme.{u}} (g : Y' ⟶ D.Y) :
    Prop where
  projectiveBirational : IsProjectiveBirational (D.σ ≫ D.f) g
  regular : IsRegularScheme Y'
  isIso_over : ∃ O : D.Y.Opens, (O : Set D.Y) = D.σ.base ⁻¹' D.Tᶜ ∧ IsIso (g ∣_ O)

variable (k)

/-- **The statement `RelRes_{n,closed}(K)` of note 45, Definition 1.4.** Each input in dimension `n` over `k` has a repair. It holds for `n = 3` by Theorem 3.1 of note 45 (`relResClosed_three`), and it is open for `n = 4` (note 45, Section 9.5). This is a definition of a proposition, not an axiom. -/
def RelResClosed (n : ℕ) : Prop :=
  ∀ D : RelResInput k n, ∃ (Y' : Scheme.{u}) (g : Y' ⟶ D.Y), D.IsRepair g

/-- **The statement `ISO^pr_n(K)` of note 45, Definition 1.5** (note 35, Definition 1.6). Let `X` be an integral variety of dimension `n` over `k` that is quasi-projective over `k`. If `X` has a projective birational morphism from a regular scheme, then it has one that is an isomorphism over the regular locus of `X`. This is a definition of a proposition, not an axiom. -/
def IsoProj (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f], AlgebraicGeometry.IsIntegral X →
    IsQuasiProjectiveOver k X f → topologicalKrullDim X = n →
    (∃ (W : Scheme.{u}) (α : W ⟶ X), IsProjectiveBirational f α ∧ IsRegularScheme W) →
      ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsProjectiveBirational f π ∧ IsRegularScheme Y ∧
        ∃ O : X.Opens, (O : Set X) = regularLocus X ∧ IsIso (π ∣_ O)

end Field

/-! ### The statements over all fields of characteristic `p` -/

/-- **The statement `H(p, n)` of note 45, Definition 1.1** (the sketch R1 of note 45, Section 11): `H_n(K)` (`ProjectiveResolutionInDimOver`) for each field `K` of characteristic `p`. This is a definition of a proposition, not an axiom. -/
def ProjectiveResolutionInDim (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], ProjectiveResolutionInDimOver k n

/-- `Singularity.ResolutionInDim p n` is `Res_n(K)` for each field `K` of characteristic `p`. -/
theorem resolutionInDim_iff_forall_over {p n : ℕ} :
    ResolutionInDim.{u} p n ↔ ∀ (k : Type u) [Field k] [CharP k p], ResolutionInDimOver k n :=
  Iff.rfl

/-- `Singularity.LocalUniformizationInDim p n` is `LU(n)(K)` for each field `K` of characteristic `p`. -/
theorem localUniformizationInDim_iff_forall_over {p n : ℕ} :
    LocalUniformizationInDim.{u} p n ↔
      ∀ (k : Type u) [Field k] [CharP k p], LocalUniformizationInDimOver k n :=
  ⟨fun h k _ _ K _ _ => h k K, fun h k K _ _ _ _ => h k K⟩

/-! ### The inputs from the literature -/

/-- **F6 of note 45: the factorization theorem of Abhyankar** [CP19, Proposition 4.2], [Abh56, Theorem 3]. Let `A ≤ T` be local subrings of a field `K`, such that `T` dominates `A`, `K` is the fraction field of `A`, and `A` and `T` are regular local rings of dimension 2. Then `T` is reached from `A` by a finite sequence of quadratic transforms (`Singularity.Algebra.IsQuadraticTransform`). This is a definition of a proposition, not an axiom. It is proved in `abhyankarTwoDimFactorization`. -/
def AbhyankarTwoDimFactorization : Prop :=
  ∀ (K : Type u) [Field K] (A T : LocalSubring K), A ≤ T →
    ∀ [IsFractionRing A.toSubring K] [IsRegularLocalRing A.toSubring]
      [IsRegularLocalRing T.toSubring], ringKrullDim A.toSubring = 2 →
        ringKrullDim T.toSubring = 2 → Relation.ReflTransGen Algebra.IsQuadraticTransform A T

/-- **F6 of note 45 holds.** This is `Singularity.Algebra.exists_regular_quadraticTransform_chain`, which is proved in Lean. -/
theorem abhyankarTwoDimFactorization : AbhyankarTwoDimFactorization.{u} := by
  intro K _ A T hAT _ _ _ hA hT
  have key : ∀ {r : LocalSubring K → LocalSubring K → Prop} {a b : LocalSubring K},
      (∀ x y, r x y → Algebra.IsQuadraticTransform x y) → Relation.ReflTransGen r a b →
        Relation.ReflTransGen Algebra.IsQuadraticTransform a b := by
    intro r a b hr h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (hr _ _ h)
  refine key ?_ (Algebra.exists_regular_quadraticTransform_chain hAT hA hT)
  exact fun _ _ h => h.1

/-- **A principalizing sequence of blowups** for the ideal sheaf `I` on `S` (note 45, F7). The morphism `π : W ⟶ S` is a composite `S = S(0) ← S(1) ← ... ← S(r) = W` of blowups (`Singularity.IsBlowup`). The centre of each blowup is a regular integral closed subscheme of `S(j)` that lies in the locus where the ideal sheaf `I 𝒪_{S(j)}` is not invertible. -/
inductive IsPrincipalizingSequence {S : Scheme.{u}} (I : S.IdealSheafData) :
    {W : Scheme.{u}} → (W ⟶ S) → Prop
  /-- The empty sequence. -/
  | refl : IsPrincipalizingSequence I (𝟙 S)
  /-- One more blowup `b : W' ⟶ W` along the centre `D`. -/
  | blowup {W W' : Scheme.{u}} {π : W ⟶ S} (D : W.IdealSheafData) (b : W' ⟶ W) :
      IsPrincipalizingSequence I π → IsRegularScheme D.subscheme →
      AlgebraicGeometry.IsIntegral D.subscheme →
      (D.support : Set W) ⊆ {w | ¬ IsInvertibleAt (pullbackStalkIdeal I π w)} →
      IsBlowup b D → IsPrincipalizingSequence I (b ≫ π)

/-- **F7 of note 45: strong principalization in dimension 3** [CP19, Proposition 4.4]. Let `S` be a regular Noetherian irreducible excellent scheme of dimension 3 and `I` a nonzero ideal sheaf on `S`. There is a principalizing sequence of blowups `π : W ⟶ S` (`IsPrincipalizingSequence`) such that `I 𝒪_W` is invertible at each point of `W`. The statement also asks that `π` is proper. This holds because `π` is a finite composite of blowups of coherent ideal sheaves on Noetherian schemes. Status: cited. CP19 proves it from [CP08, Proposition 4.2] and [CP15, Theorem II.3]. This is a definition of a proposition, not an axiom. -/
def StrongPrincipalizationThree : Prop :=
  ∀ (S : Scheme.{u}) [IsNoetherian S] [IrreducibleSpace S], IsExcellentScheme S →
    IsRegularScheme S → topologicalKrullDim S = 3 → ∀ I : S.IdealSheafData, I ≠ ⊥ →
      ∃ (W : Scheme.{u}) (π : W ⟶ S), IsPrincipalizingSequence I π ∧ IsProper π ∧
        ∀ w : W, IsInvertibleAt (pullbackStalkIdeal I π w)

/-- **F8 of note 45: resolution of surfaces** [Lip78], in the form that note 45, F8 derives from it. For each field `k`, each variety over `k` of dimension at most 2 that is quasi-projective over `k` has a projective resolution: `H_2(K)` (`ProjectiveResolutionInDimOver k 2`). Lipman proves that alternately normalizing and blowing up the singular closed points of a reduced excellent Noetherian scheme of dimension at most 2 stops at a regular scheme. Status: cited. This is a definition of a proposition, not an axiom. -/
def LipmanSurfaces : Prop :=
  ∀ (k : Type u) [Field k], ProjectiveResolutionInDimOver k 2

/-- **The inputs of note 45, Corollary 8.3, from the literature.** The field `abhyankar` (F6, [CP19, Proposition 4.2]) is proved in Lean and has a default value. The fields `strongPrincipalization` (F7, [CP19, Proposition 4.4]) and `lipman` (F8, [Lip78]) are cited. [CP19, Theorem 1.1] is not a field. -/
structure ProjectiveInputsThree : Prop where
  /-- F6, [CP19, Proposition 4.2] = [Abh56, Theorem 3]. Proved in Lean. -/
  abhyankar : AbhyankarTwoDimFactorization.{u} := abhyankarTwoDimFactorization
  /-- F7, [CP19, Proposition 4.4]. Cited. -/
  strongPrincipalization : StrongPrincipalizationThree.{u}
  /-- F8, [Lip78], as `H_2(K)` for each field `K`. Cited. -/
  lipman : LipmanSurfaces.{u}

/-! ### The theorems of note 45 as named propositions -/

/-- **Theorem 7.1 of note 45: `H_n(K)` gives `Res_n(K)`**, for each field `k` and each `n`. Status: proved in note 45. Proved in Lean in `Singularity.General.G8Patching.HImpliesRes` (`resolution_of_projectiveResolution_of_standard`) from the cited standard fact `ExtensionOfModification`. The proof glues blowups of coherent ideal sheaves over an affine cover `V_1, ..., V_r`. Each step over `V_i` is a blowup, so a projective morphism, and a composite of projective morphisms over the affine `V_i` is projective [Stacks, Tags 0C4P and 087S] (referee report 45a on note 45, the citation fix to Theorem 7.1). It needs F1 (a projective birational morphism onto a quasi-projective integral scheme is a blowup), F3 (gluing of ideal sheaves) and the extension of coherent ideal sheaves, which are not in Mathlib. In Lean these three facts enter only through `ExtensionOfModification`. This is a definition of a proposition, not an axiom. -/
def resolution_of_projectiveResolution : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ), ProjectiveResolutionInDimOver k n → ResolutionInDimOver k n

/-- **Theorem 3.1 of note 45: `RelRes_{3,closed}(K)` for each field `K`**, from F7 and F6. Status: proved in note 45 from the cited F6 and F7, not in Lean. This is a definition of a proposition, not an axiom. -/
def relResClosed_three : Prop :=
  StrongPrincipalizationThree.{u} → AbhyankarTwoDimFactorization.{u} →
    ∀ (k : Type u) [Field k], RelResClosed k 3

/-- **Theorem 6.1 of note 45: `ISO^pr_3(K)` for each field `K`**, from F7 and F6. Status: proved in note 45 from the cited F6 and F7, not in Lean. This is a definition of a proposition, not an axiom. -/
def isoPr_three : Prop :=
  StrongPrincipalizationThree.{u} → AbhyankarTwoDimFactorization.{u} →
    ∀ (k : Type u) [Field k], IsoProj k 3

/-- **Theorem 6.2 of note 45, first equivalence: `H_3(K) ↔ LU(3)(K)` for each field `K`**, from F7, F6 and F8. Status: proved in note 45 from the cited F6, F7 and F8, not in Lean. The proof of `LU(3)(K) → H_3(K)` uses note 31, Theorem 3.2 (F9) and Theorem 6.1 of note 45. This is a definition of a proposition, not an axiom. -/
def h_three_iff_lu_three : Prop :=
  StrongPrincipalizationThree.{u} → AbhyankarTwoDimFactorization.{u} → LipmanSurfaces.{u} →
    ∀ (k : Type u) [Field k], ProjectiveResolutionInDimOver k 3 ↔ LocalUniformizationInDimOver k 3

/-! ### H implies Res -/

section Induction

variable {p n : ℕ}

/-- **`H_n(K)` is monotone in `n`.** A variety of dimension at most `m` has dimension at most `n`. -/
theorem projectiveResolutionInDimOver_mono {k : Type u} [Field k] {m : ℕ} (hmn : m ≤ n)
    (h : ProjectiveResolutionInDimOver k n) : ProjectiveResolutionInDimOver k m :=
  fun X f _ hq hX => h X f hq (hX.trans (by exact_mod_cast hmn))

/-- **`H(p, n)` gives `H(p, m)` for each `m ≤ n`** (note 45, proof of Corollary 8.3: "H is monotone in m"). -/
theorem projectiveResolutionInDim_mono {m : ℕ} (hmn : m ≤ n)
    (h : ProjectiveResolutionInDim.{u} p n) : ProjectiveResolutionInDim.{u} p m :=
  fun k _ _ => projectiveResolutionInDimOver_mono hmn (h k)

/-- **Theorem 7.1 of note 45 gives `H(p, n) → Res(p, n)`** (the theorem of the sketch R1 of note 45, Section 11). The hypothesis `h71` is Theorem 7.1, which is not proved in Lean. -/
theorem resolutionInDim_of_projectiveResolutionInDim
    (h71 : resolution_of_projectiveResolution.{u}) (h : ProjectiveResolutionInDim.{u} p n) :
    ResolutionInDim.{u} p n :=
  fun k _ _ => h71 k n (h k)

/-! ### The projective step and the induction -/

/-- **The projective step `PatchStep^pr(p, n)` of note 45, Corollary 8.2** (the sketch R2 of note 45, Section 11). If local uniformization holds in each transcendence degree `m ≤ n` over fields of characteristic `p`, and `H(p, n - 1)` holds, then `H(p, n)` holds. Status: open for each `n ≥ 4` (note 45, Corollary 8.2). This is a definition of a proposition, not an axiom. -/
def PatchStepProjInDim (p n : ℕ) : Prop :=
  (∀ m ≤ n, LocalUniformizationInDim.{u} p m) → ProjectiveResolutionInDim.{u} p (n - 1) →
    ProjectiveResolutionInDim.{u} p n

/-- **`H(p, n)` gives the projective step in dimension `n`**, because the conclusion holds. -/
theorem patchStepProjInDim_of_projectiveResolutionInDim
    (h : ProjectiveResolutionInDim.{u} p n) : PatchStepProjInDim.{u} p n :=
  fun _ _ => h

/-- **`H(p, m)` up to `N` from `H(p, 3)` and the projective steps.** Assume `H(p, 3)`, local uniformization in each transcendence degree `m ≤ N`, and `PatchStepProjInDim p m` for each `m` with `4 ≤ m ≤ N`. Then `H(p, m)` holds for each `m ≤ N`. The proof is an induction on `m`. -/
theorem projectiveResolutionInDim_of_patchStepProj {N : ℕ}
    (h3 : ProjectiveResolutionInDim.{u} p 3)
    (hstep : ∀ m, 4 ≤ m → m ≤ N → PatchStepProjInDim.{u} p m)
    (hlu : ∀ m ≤ N, LocalUniformizationInDim.{u} p m) :
    ∀ m ≤ N, ProjectiveResolutionInDim.{u} p m := by
  intro m
  induction m with
  | zero => exact fun _ => projectiveResolutionInDim_mono (Nat.zero_le 3) h3
  | succ m ih =>
    intro hm
    by_cases h4 : m + 1 ≤ 3
    · exact projectiveResolutionInDim_mono h4 h3
    · exact hstep (m + 1) (by omega) hm (fun j hj => hlu j (hj.trans hm)) (ih (by omega))

/-- **The projective induction with `H(p, 3)` as a hypothesis** (the theorem of the sketch R2 of note 45, Section 11). Assume Theorem 7.1 of note 45 (`h71`), `H(p, 3)` and `PatchStepProjInDim p n` for each `n` with `4 ≤ n ≤ N`. Then `PatchInDim p n` holds for each `n ≤ N`. -/
theorem patchInDim_of_patchStepProj {N : ℕ} (h71 : resolution_of_projectiveResolution.{u})
    (h3 : ProjectiveResolutionInDim.{u} p 3)
    (hstep : ∀ n, 4 ≤ n → n ≤ N → PatchStepProjInDim.{u} p n) :
    ∀ n ≤ N, PatchInDim.{u} p n := fun n hn hlu =>
  resolutionInDim_of_projectiveResolutionInDim h71
    (projectiveResolutionInDim_of_patchStepProj h3 (fun m hm hmn => hstep m hm (hmn.trans hn))
      hlu n le_rfl)

/-- **`H(p, n)` for `n ≤ 3` from local uniformization up to `n`** (note 45, proof of Corollary 8.3, the case `m ≤ 3`). For `n ≤ 2`, `H(p, n)` follows from F8 with no other hypothesis. For `n = 3`, Theorem 6.2 of note 45 (`h62`) gives `H_3(K)` from `LU(3)(K)` for each field `K` of characteristic `p`. -/
theorem projectiveResolutionInDim_le_three (hC : ProjectiveInputsThree.{u})
    (h62 : h_three_iff_lu_three.{u}) (hlu : ∀ m ≤ n, LocalUniformizationInDim.{u} p m)
    (hn : n ≤ 3) : ProjectiveResolutionInDim.{u} p n := by
  by_cases h2 : n ≤ 2
  · exact fun k _ _ => projectiveResolutionInDimOver_mono h2 (hC.lipman k)
  · obtain rfl : n = 3 := by omega
    intro k _ _
    exact (h62 hC.strongPrincipalization hC.abhyankar hC.lipman k).mpr
      (localUniformizationInDim_iff_forall_over.mp (hlu 3 le_rfl) k)

/-- **`H(p, m)` up to `N` from the projective steps** (note 45, proof of Corollary 8.3). Assume the inputs F6, F7 and F8 (`hC`), Theorem 6.2 of note 45 (`h62`), local uniformization in each transcendence degree `m ≤ N`, and `PatchStepProjInDim p m` for each `m` with `4 ≤ m ≤ N`. Then `H(p, m)` holds for each `m ≤ N`. -/
theorem projectiveResolutionInDim_of_patchStepProj_inputs {N : ℕ}
    (hC : ProjectiveInputsThree.{u}) (h62 : h_three_iff_lu_three.{u})
    (hstep : ∀ m, 4 ≤ m → m ≤ N → PatchStepProjInDim.{u} p m)
    (hlu : ∀ m ≤ N, LocalUniformizationInDim.{u} p m) :
    ∀ m ≤ N, ProjectiveResolutionInDim.{u} p m := by
  intro m
  induction m with
  | zero =>
    intro h0
    exact projectiveResolutionInDim_le_three hC h62 (fun j hj => hlu j (hj.trans h0))
      (Nat.zero_le 3)
  | succ m ih =>
    intro hm
    by_cases h4 : m + 1 ≤ 3
    · exact projectiveResolutionInDim_le_three hC h62 (fun j hj => hlu j (hj.trans hm)) h4
    · exact hstep (m + 1) (by omega) hm (fun j hj => hlu j (hj.trans hm)) (ih (by omega))

/-- **Note 45, Corollary 8.3 (the projective induction).** Assume the inputs F6, F7 and F8 (`hC`: [CP19, Propositions 4.2 and 4.4] and [Lip78]), Theorem 6.2 of note 45 (`h62`), Theorem 7.1 of note 45 (`h71`), and `PatchStepProjInDim p n` for each `n` with `4 ≤ n ≤ N`. Then `PatchInDim p n` holds for each `n ≤ N`: local uniformization in each transcendence degree `m ≤ n` gives `ResolutionInDim p n`. [CP19, Theorem 1.1] is not used. -/
theorem patchInDim_of_patchStepProj_inputs {N : ℕ} (hC : ProjectiveInputsThree.{u})
    (h62 : h_three_iff_lu_three.{u}) (h71 : resolution_of_projectiveResolution.{u})
    (hstep : ∀ n, 4 ≤ n → n ≤ N → PatchStepProjInDim.{u} p n) :
    ∀ n ≤ N, PatchInDim.{u} p n := fun n hn hlu =>
  resolutionInDim_of_projectiveResolutionInDim h71
    (projectiveResolutionInDim_of_patchStepProj_inputs hC h62
      (fun m hm hmn => hstep m hm (hmn.trans hn)) hlu n le_rfl)

/-- **`PatchInDim p n` for each `n ≤ 3`** (note 45, the paragraph after Corollary 8.3). It follows from the inputs F6, F7 and F8 (`hC`), Theorem 6.2 (`h62`) and Theorem 7.1 (`h71`) of note 45. [CP19, Theorem 1.1] is not used. -/
theorem patchInDim_le_three (hC : ProjectiveInputsThree.{u}) (h62 : h_three_iff_lu_three.{u})
    (h71 : resolution_of_projectiveResolution.{u}) (hn : n ≤ 3) : PatchInDim.{u} p n :=
  patchInDim_of_patchStepProj_inputs (N := 3) hC h62 h71
    (fun _ h4 h3 => absurd (h4.trans h3) (by omega)) n hn

/-- **The projective steps give G8.** Assume the inputs F6, F7 and F8 (`hC`), Theorem 6.2 (`h62`) and Theorem 7.1 (`h71`) of note 45. If `PatchStepProjInDim p n` holds for each prime `p` and each `n ≥ 4`, then `Singularity.General.G8` holds. -/
theorem g8_of_patchStepProj (hC : ProjectiveInputsThree.{u}) (h62 : h_three_iff_lu_three.{u})
    (h71 : resolution_of_projectiveResolution.{u})
    (hstep : ∀ p n : ℕ, p.Prime → 4 ≤ n → PatchStepProjInDim.{u} p n) : G8.{u} :=
  fun p n hp => patchInDim_of_patchStepProj_inputs hC h62 h71
    (fun m hm _ => hstep p m hp hm) n le_rfl

end Induction

/-- **`H(p, 3)` for a prime `p`** (note 45, Corollary 6.3). The hypothesis `h13` is the named cited statement `Singularity.localUniformization_three`: local uniformization in transcendence degree 3 over each field of characteristic `p`. Note 45 obtains it from [CP19, Theorem 1.1(i)]. The published proof of [CP19, Theorem 1.1(i)] uses [CP19, Theorem 1.1(ii)] for `Spec Â`, where `Â` is the completion of a quasi-excellent local domain of dimension 3, through [CP19, Proposition 4.8]. [CP19, Theorem 1.1(ii)] rests on the sketch in [CP19, Proposition 4.6, Step 4]. So this result depends on that sketch, as handbook Corollary 12.35.8 does (note 45, Section 6.3, statement (M); referee report 45a). With the inputs F6, F7 and F8 (`hC`), Theorem 6.2 of note 45 (`h62`) gives `H_3(K)` for each field `K` of characteristic `p`. -/
theorem projectiveResolutionInDim_three (h13 : localUniformization_three.{u})
    (hC : ProjectiveInputsThree.{u}) (h62 : h_three_iff_lu_three.{u}) {p : ℕ} (hp : p.Prime) :
    ProjectiveResolutionInDim.{u} p 3 :=
  fun k _ _ => (h62 hC.strongPrincipalization hC.abhyankar hC.lipman k).mpr
    (localUniformizationInDim_iff_forall_over.mp (h13 p hp) k)

end Singularity.General.G8Patching

namespace Singularity.General.KnownInputs

open G8Patching

/-- **`H(p, 3)` for a prime `p`, with the known inputs** (note 45, Corollary 6.3). The field `luThree` of `KnownInputs` is the cited statement `Singularity.localUniformization_three`. See `Singularity.General.G8Patching.projectiveResolutionInDim_three` for the dependence of this input on the sketch in [CP19, Proposition 4.6, Step 4]. -/
theorem projectiveResolutionInDim_three (K : KnownInputs.{u}) (hC : ProjectiveInputsThree.{u})
    (h62 : h_three_iff_lu_three.{u}) {p : ℕ} (hp : p.Prime) : ProjectiveResolutionInDim.{u} p 3 :=
  G8Patching.projectiveResolutionInDim_three K.luThree hC h62 hp

end Singularity.General.KnownInputs
