/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Embedded
import Singularity.Fidelity.Fundamental
import Singularity.Fidelity.LocalUniformization

/-!
# The statements of Target T8

This file is Level 0 of the Lean work on Target T8 (milestone S16, issue #686). Target T8 is the patching statement in dimension 4 for one integral variety: Conjecture 2.9.7 of Volume 9 of the handbook (`Patch_4`, Form 1, node SG0000001J). Let `p` be a prime, let `k` be a field of characteristic `p`, and let `X` be an integral variety of dimension 4 over `k`. Assume that each valuation of `k(X)/k` with a center on `X` has local uniformization. Then there is a proper birational morphism `X' → X` with `X'` regular.

The file states Target T8, the embedded form (Conjecture 2.9.8), the problem on two models (Conjecture 2.9.9) and the embedded form of local uniformization (Definition 2.9.1, part 3). The three conjectures are open for each prime `p`. They are definitions of propositions, and this file does not prove them. The file proves the small facts that show that the statements are not empty: the embedded form of local uniformization gives the plain form, Form 1 gives Form 2, and each statement holds in its trivial case.

## Main definitions

* `IsModel`: a model of `K/k` in the sense of Zariski, as a nonempty finite set of affine models with the valuative condition of separatedness.
* `HasCenterOn`: a valuation has a center on a model.
* `IsProperBirational`: a proper birational morphism of models.
* `IsRegularModel`: each local ring of a model is regular.
* `HasEmbeddedLocalUniformization`: the embedded form of local uniformization with the chain of divisibility (Definition 2.9.1, part 3).
* `PatchFour`: Target T8, Conjecture 2.9.7 (`Patch_4`, Form 1).
* `PatchFourEmbedded`: Conjecture 2.9.8 (`Patch_4`, Form 2).
* `TwoModelsFour`: Conjecture 2.9.9 (`E_4`, the problem on two models).

## Main results

* `hasLocalUniformization_of_hasEmbeddedLocalUniformization`: the embedded form gives the plain form (the case `q = 0`).
* `patchFourEmbedded_of_patchFour`: Form 1 gives Form 2.
* `isModel_singleton`, `exists_isModel`: an affine model is a model, so each function field has a model.
* `isProperBirational_refl`: the identity of a model is a proper birational morphism.
* `hasRegularCenterOn_of_isRegularModel`: each valuation with a center on a regular model has a regular center on it.
* `patchFour_conclusion_of_isRegularModel`: the conclusion of `PatchFour` and of `PatchFourEmbedded` holds for a regular model, with `X' = X`.
* `twoModelsFour_conclusion_self`: the conclusion of `TwoModelsFour` holds when the two models are the same.
* `hasRegularCenterOn_of_patchFour_conclusion`: the conclusion of `PatchFour` for `X` gives each valuation with a center on `X` a regular center on `X'`. So the conclusion is not trivially true.

## The choices

Mathlib has no function field of a scheme over `k` as an extension of `k`, and no birational morphisms. So the models are the models of Zariski, as in `Singularity/Statements/Fundamental.lean`. A model of `K/k` is a set `M` of affine models of `K/k`, the charts. Its points are the local rings `B_q` for `B ∈ M` and `q` a prime of `B`. `IsModel k M` asks for these conditions.
* `M` is finite and not empty.
* Each chart is an affine model of `K/k` (`IsAffineModel`).
* If a valuation `V` contains two charts `A` and `A'`, then `A` is contained in the local ring of `A'` at the center of `V`. This is the valuative condition of separatedness of `IsCompleteNormalModel`.

Unlike `IsCompleteNormalModel`, the model need not be complete or normal. An integral variety `X` with function field `K` is a model of `K/k` in the sense of the handbook. Its affine open sets in a finite cover give the charts. Conversely, the charts of `IsModel k M` glue to an integral separated scheme of finite type over `k` with function field `K`. Two charts `A` and `A'` meet in the set of the primes `q` of `A` with `A' ⊆ A_q`, which is open because `A'` is finitely generated. The condition of separatedness says that then `A_q` is a local ring of `A'`. So a model of Target T8 is `IsModel k M` for a function field `K` with `Algebra.trdeg k K = 4`.

A valuation of `K/k` has a center on the model `M` if it contains a chart (`HasCenterOn`). Then the center is unique (`Singularity.T8Models.centerLocalRing_eq_of_isModel`). A morphism `W → M` of models that is the identity on `K` is `ModelDominates W M`: each local ring of `W` dominates a local ring of `M`. The morphism is proper if and only if each valuation of `K/k` with a center on `M` has a center on `W`. This is the valuative criterion of properness, in the form with the valuation rings of the function field ([Har, Chapter II, Theorem 4.7 and Exercise 4.5]). The handbook uses the same form in the setup of Section 2.9. `IsProperBirational W M` asks for both conditions.

A model is regular if each local ring of each chart is a regular local ring (`IsRegularModel`). This is the condition on all points, not only on the centers of valuations. Each prime of a chart is the center of a valuation (`Singularity.exists_valuationSubring_of_isPrime`), so the two conditions are the same.

The hypothesis of Target T8 is that each valuation `V` with a center on `X` has local uniformization. Here it is `HasLocalUniformization k V`, the affine form of `Singularity/Statements/LocalUniformization.lean`. The docstring of that file proves that it is the same as Definition 4.1.1 of Volume 3, which is Definition 2.9.1, part 1.

The embedded form `HasEmbeddedLocalUniformization` is in the same affine form. The model `X` with a center `x` of `V` is given by a finite subset `s` of `V`, the generators of an affine chart around `x`. The elements `f_1, ..., f_q` of `𝒪_{X,x}` are elements of `V`, numbered so that their values increase. With the valuation `v` of Mathlib, which is multiplicative, `ν(f_i) ≤ ν(f_j)` is `v(f_j) ≤ v(f_i)`. The conclusion is an affine model `A` with `s ⊆ A ⊆ V` and `f_i ∈ A`, such that the local ring `A_P` at the center `P = m_V ∩ A` is regular and has a regular system of parameters `u` (`IsRegularSystemOfParameters` of `Singularity/Statements/Embedded.lean`). Each `f_i` is a unit of `A_P` times a monomial in `u`, and `f_i` divides `f_j` in `A_P` for `i ≤ j`. The condition `f_i ∈ A` is no loss. If `f_i ∈ A_P`, then `A[f_1, ..., f_q]` is an affine model in `A_P`, and its local ring at the center of `V` is `A_P` (`Singularity.centerLocalization_eq_of_le`). As for the plain form, a chart around the center on `X'` gives the affine model, and the closure of the graph of `Spec A ⇢ X` gives `X'`. With `q = 0` the definition is `HasRegularCenter k V s` for each `s`, which is `HasLocalUniformization k V` (`hasLocalUniformization_of_hasEmbeddedLocalUniformization`).

In the problem on two models `TwoModelsFour`, the morphisms `π_i : Y → X_i` are dominations. They are morphisms over `S`: two morphisms `Y → S` that are the identity on `K` agree, because `S` is separated. The condition `π_1⁻¹(Reg X_1) ∪ π_2⁻¹(Reg X_2) ⊆ Reg Y` is stated with valuations: each valuation with a regular center on `X_1` or on `X_2` has a regular center on `Y`. This is the same condition. Each point `y` of `Y` is the center of a valuation `V`, and `π_i(y)` is the center of `V` on `X_i` (`Singularity.T8Models.centerLocalRing_subset_of_modelDominates`). Conversely, a valuation with a center on `X_i` has a center on `S`, and so on `Y`, because `Y → S` is proper. The statement `FundamentalTheoremInDim` of `Singularity/Statements/Fundamental.lean` uses the same form.

The field `k` is any field with `CharP k p`, as in Conjecture 2.9.7. The statements take `p : ℕ` with no hypothesis. Target T8 is `PatchFour p` for a prime `p`. The handbook asks for a proper morphism in Conjectures 2.9.7 to 2.9.9, so no change from projective to proper is made.

## What is not proved

This file does not prove `PatchFour`, `PatchFourEmbedded` or `TwoModelsFour`. They are open for each prime `p`. It does not prove that `PatchFourEmbedded` gives `PatchFour`, which is not known. It does not prove that the two forms of local uniformization are the same.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977.
* [NS14] J. Novacoski and M. Spivakovsky, *Reduction of local uniformization to the rank one case*, arXiv 1204.4751.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960.
-/

open IsLocalRing

universe u

namespace Singularity.T8Statements

section Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The set `M` of affine models of `K/k` is a model of `K/k` in the sense of Zariski:
* `M` is finite and not empty;
* each member of `M` is an affine model of `K/k`;
* if a valuation `V` contains two members `A` and `A'` of `M`, then `A` is contained in the local ring of `A'` at the center of `V` (the model is separated).

This is an integral separated scheme of finite type over `k` with function field `K`. Unlike `IsCompleteNormalModel`, the model need not be complete or normal. The docstring of the file explains the choice. -/
def IsModel (M : Set (Subalgebra k K)) : Prop :=
  M.Nonempty ∧ M.Finite ∧ (∀ A ∈ M, IsAffineModel A) ∧
    ∀ A ∈ M, ∀ A' ∈ M, ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) →
      (∀ a : A', (a : K) ∈ V) → (A : Set K) ⊆ centerLocalRing V A'

/-- The valuation subring `V` has a center on the model `M`: it contains a chart of `M`. Then `V` contains `k`. -/
def HasCenterOn (V : ValuationSubring K) (M : Set (Subalgebra k K)) : Prop :=
  ∃ A ∈ M, ∀ a : A, (a : K) ∈ V

/-- The model `W` is proper and birational over the model `M`: `W` dominates `M`, and each valuation with a center on `M` has a center on `W`. This is a proper birational morphism `W → M` by the valuative criterion of properness. -/
def IsProperBirational (W M : Set (Subalgebra k K)) : Prop :=
  ModelDominates W M ∧ ∀ V : ValuationSubring K, HasCenterOn V M → HasCenterOn V W

/-- The model `M` is regular: for each chart `A` of `M` and each prime `P` of `A`, the localization `A_P` is a regular local ring. -/
def IsRegularModel (M : Set (Subalgebra k K)) : Prop :=
  ∀ A ∈ M, ∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)

variable (k) in
/-- The embedded form of local uniformization (Definition 2.9.1, part 3, of Volume 9): let `s` be a finite subset of `V`, and let `f_1, ..., f_q` be nonzero elements of `V` with `ν(f_1) ≤ ... ≤ ν(f_q)`. Then there is an affine model `A` of `K/k` with `s ⊆ A ⊆ V` and `f_i ∈ A`, with these properties. Let `P = m_V ∩ A` be the center of `V`. The local ring `A_P` is regular and has a regular system of parameters `u`. Each `f_i` is a unit of `A_P` times a monomial in `u`. If `i ≤ j`, then `f_i` divides `f_j` in `A_P`.

The valuation `v` of Mathlib is multiplicative, so `ν(f_i) ≤ ν(f_j)` is `v(f_j) ≤ v(f_i)`. The docstring of the file explains the affine form. -/
def HasEmbeddedLocalUniformization (V : ValuationSubring K) : Prop :=
  ∀ s : Finset K, (∀ x ∈ s, x ∈ V) → ∀ (q : ℕ) (f : Fin q → K), (∀ i, f i ∈ V) →
    (∀ i, f i ≠ 0) → (∀ i j, i ≤ j → V.valuation (f j) ≤ V.valuation (f i)) →
      ∃ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) (hf : ∀ i, f i ∈ A),
        IsAffineModel A ∧ (s : Set K) ⊆ A ∧
        IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) ∧
        ∃ u : Finset (Localization.AtPrime (valuationCenter V A h)),
          IsRegularSystemOfParameters u ∧
          (∀ i, ∃ (w : (Localization.AtPrime (valuationCenter V A h))ˣ)
            (e : Localization.AtPrime (valuationCenter V A h) → ℕ),
              algebraMap A (Localization.AtPrime (valuationCenter V A h)) ⟨f i, hf i⟩ =
                w * ∏ x ∈ u, x ^ e x) ∧
          ∀ i j, i ≤ j →
            algebraMap A (Localization.AtPrime (valuationCenter V A h)) ⟨f i, hf i⟩ ∣
              algebraMap A (Localization.AtPrime (valuationCenter V A h)) ⟨f j, hf j⟩

end Model

/-! ### The statements -/

/-- **Target T8**, Conjecture 2.9.7 of Volume 9 (`Patch_4`, Form 1, node SG0000001J). Let `k` be a field of characteristic `p`, let `K` be a function field of transcendence degree 4 over `k`, and let `M` be a model of `K/k`. Assume that each valuation of `K/k` with a center on `M` has local uniformization. Then there is a regular model `W` of `K/k` with a proper birational morphism `W → M`.

Target T8 is this statement for a prime `p`. It is open for each prime `p`. -/
def PatchFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = 4 → ∀ M : Set (Subalgebra k K), IsModel k M →
      (∀ V : ValuationSubring K, HasCenterOn V M → HasLocalUniformization k V) →
        ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W

/-- Conjecture 2.9.8 of Volume 9 (`Patch_4`, Form 2): `PatchFour` with the embedded form of local uniformization as the hypothesis. It is open for each prime `p`. -/
def PatchFourEmbedded (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = 4 → ∀ M : Set (Subalgebra k K), IsModel k M →
      (∀ V : ValuationSubring K, HasCenterOn V M → HasEmbeddedLocalUniformization k V) →
        ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W

/-- Conjecture 2.9.9 of Volume 9 (`E_4`, the problem on two models). Let `k` be a field of characteristic `p`, let `K` be a function field of transcendence degree 4 over `k`, and let `X₁ → S` and `X₂ → S` be proper birational morphisms of models of `K/k`. Then there is a model `Y` with a proper birational morphism `Y → S` that dominates `X₁` and `X₂`, such that each valuation with a regular center on `X₁` or on `X₂` has a regular center on `Y`.

The last condition is `π₁⁻¹(Reg X₁) ∪ π₂⁻¹(Reg X₂) ⊆ Reg Y`. The docstring of the file explains why. It is open for each prime `p`. -/
def TwoModelsFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = 4 → ∀ S X₁ X₂ : Set (Subalgebra k K), IsModel k S → IsModel k X₁ →
      IsModel k X₂ → IsProperBirational X₁ S → IsProperBirational X₂ S →
        ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X₁ ∧
          ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
            HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y

/-! ### The embedded form gives the plain form -/

section Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The embedded form of local uniformization gives the plain form `HasLocalUniformization`. Apply the embedded form to the empty family, `q = 0`. Its conclusion contains `HasRegularCenter k V s`. -/
theorem hasLocalUniformization_of_hasEmbeddedLocalUniformization {V : ValuationSubring K}
    (h : HasEmbeddedLocalUniformization k V) : HasLocalUniformization k V := by
  intro s hs
  obtain ⟨A, hA, -, hmod, hsA, hreg, -⟩ :=
    h s hs 0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨A, hA, hmod, hsA, hreg⟩

/-! ### Models -/

/-- An affine model is a model with one chart. The condition of separatedness holds because a chart is contained in its local ring at the center of each valuation. -/
theorem isModel_singleton {A : Subalgebra k K} (hA : IsAffineModel A) : IsModel k {A} := by
  refine ⟨Set.singleton_nonempty A, Set.finite_singleton A, fun B hB => ?_, ?_⟩
  · rw [Set.mem_singleton_iff.mp hB]
    exact hA
  · intro B hB B' hB' V _ _
    rw [Set.mem_singleton_iff.mp hB, Set.mem_singleton_iff.mp hB']
    exact Fidelity.centerLocalRing_subset V A

/-- Each function field has a model. The trivial valuation has local uniformization (`Singularity.Fidelity.hasLocalUniformization_top`), and this gives an affine model. -/
theorem exists_isModel (hK : IsFunctionField k K) : ∃ M : Set (Subalgebra k K), IsModel k M := by
  obtain ⟨A, -, hA, -, -⟩ := Fidelity.hasLocalUniformization_top hK ∅ (by simp)
  exact ⟨{A}, isModel_singleton hA⟩

/-- The identity of a model is a proper birational morphism. -/
theorem isProperBirational_refl (M : Set (Subalgebra k K)) : IsProperBirational M M :=
  ⟨Fidelity.modelDominates_refl M, fun _ h => h⟩

/-- If a valuation `V` has a center on a regular model `M`, then `V` has a regular center on `M`. -/
theorem hasRegularCenterOn_of_isRegularModel {M : Set (Subalgebra k K)} (hM : IsRegularModel M)
    {V : ValuationSubring K} (hV : HasCenterOn V M) : HasRegularCenterOn V M := by
  obtain ⟨A, hAM, hAV⟩ := hV
  exact ⟨A, hAM, hAV, hM A hAM ⟨valuationCenter V A hAV, inferInstance⟩⟩

/-! ### Fidelity -/

/-- The conclusion of `PatchFour` and of `PatchFourEmbedded` holds for a regular model `M`: take `W = M`. -/
theorem patchFour_conclusion_of_isRegularModel {M : Set (Subalgebra k K)} (hM : IsModel k M)
    (hreg : IsRegularModel M) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W :=
  ⟨M, hM, isProperBirational_refl M, hreg⟩

/-- The conclusion of `TwoModelsFour` holds when the two models are the same: take `Y = X`. -/
theorem twoModelsFour_conclusion_self {S X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hXS : IsProperBirational X S) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X ∧
      ModelDominates Y X ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V X ∨ HasRegularCenterOn V X → HasRegularCenterOn V Y :=
  ⟨X, hX, hXS, Fidelity.modelDominates_refl X, Fidelity.modelDominates_refl X,
    fun _ h => h.elim id id⟩

/-- The conclusion of `PatchFour` for `M` is not trivially true: it gives each valuation with a center on `M` a regular center on the new model `W`. This is the existence form of local uniformization (Definition 2.9.1, part 2) for these valuations. -/
theorem hasRegularCenterOn_of_patchFour_conclusion {M W : Set (Subalgebra k K)}
    (hWM : IsProperBirational W M) (hW : IsRegularModel W) {V : ValuationSubring K}
    (hV : HasCenterOn V M) : HasRegularCenterOn V W :=
  hasRegularCenterOn_of_isRegularModel hW (hWM.2 V hV)

end Model

/-! ### Form 1 gives Form 2 -/

/-- Form 1 gives Form 2: `PatchFour p` implies `PatchFourEmbedded p`, because the embedded form of local uniformization gives the plain form. -/
theorem patchFourEmbedded_of_patchFour {p : ℕ} (h : PatchFour.{u} p) : PatchFourEmbedded.{u} p := by
  intro k K _ _ _ _ hK htr M hM hLU
  exact h k K hK htr M hM fun V hV => hasLocalUniformization_of_hasEmbeddedLocalUniformization (hLU V hV)

end Singularity.T8Statements
