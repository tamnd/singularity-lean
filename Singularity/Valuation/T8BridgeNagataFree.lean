/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8AnyField
import Singularity.Valuation.T8RelativeNagata
import Singularity.Valuation.T8NagataMain

/-!
# Target T8 with no hypothesis of Nagata

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. File L14 of the plan of box E9n.

File L13 proves the theorem of Nagata for each field extension `K/k` (`T8Nagata.nagataCompactification`, Vojta, Theorem 4.1). This file removes the hypothesis of Nagata from the theorems of Target T8 that take it. The old theorems with the suffix `_of_nagata` stay. Each theorem here applies one of them to `T8Nagata.nagataCompactification`.

## Main results

* `nagataCompactificationFour`, `nagataCompactificationFourAllFields`: the named statements `T8Bridge.NagataCompactificationFour p` and `T8AnyField.NagataCompactificationFourAllFields p` are true.
* `completeNormalCompletion`: each model has a normal completion.
* `weakPrincipalizationFourModel_of_kernel`: K1 gives the model form of K1 (Volume 9, Theorem 12.14.14).
* `weakPrincipalizationModelBridge`: the bridge S5b is true.
* `patchFourAlgClosed_of_kernels`, `twoModelsFourAlgClosed_of_kernels`: K1 and K2 in the projective form give Target T8 over algebraically closed fields.
* `patchFour_conclusion_of_kernelsProj`, `patchFour_of_kernelsProj_allFields`, `patchFourOfAlgClosed_of_kernelsProj_allFields`: K1 and K2 in the projective form over every field give Target T8 over every field and the box K5.
* `patchFourAlgClosed_of_fundamentalTheoremInDim`, `twoModelsFourAlgClosed_of_fundamentalTheoremInDim`: `Fund_4` gives Target T8 over algebraically closed fields.
* `exists_relativeCompletion`, `exists_relativeCompletion_hasLocalRingsIn`: the relative compactification (Volume 9, Proposition 12.14.11).

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Theorem 4.1.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962).
* The handbook, Volume 9, Proposition 12.1.7, Corollary 12.1.13, Proposition 12.14.11 and Theorem 12.14.14.
-/

universe u

namespace Singularity.T8BridgeNagataFree

open T8Statements T8Reductions T8FundamentalRoute T8Completion T8RemovalModel T8Bridge
  T8AnyField T8Nagata

/-! ### The named statements of Nagata -/

/-- `NagataCompactificationFour p` is true: the theorem of Nagata holds for each function field of dimension 4 over each algebraically closed field of characteristic `p`. -/
theorem nagataCompactificationFour (p : ℕ) : NagataCompactificationFour.{u} p :=
  fun k K _ _ _ _ _ _ _ => nagataCompactification k K

/-- `NagataCompactificationFourAllFields p` is true: the theorem of Nagata holds for each function field of dimension 4 over each field of characteristic `p`. -/
theorem nagataCompactificationFourAllFields (p : ℕ) : NagataCompactificationFourAllFields.{u} p :=
  fun k K _ _ _ _ _ _ => nagataCompactification k K

/-! ### One field -/

section OneField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Each model of `K/k` has a normal completion: the normalization of a complete model that contains it. -/
theorem completeNormalCompletion : CompleteNormalCompletion k K :=
  completeNormalCompletion_of_nagataCompactification (nagataCompactification k K)

/-- **Theorem 12.14.14 of Volume 9.** The kernel K1 over `k` gives the form of K1 in the language of models, for `trdeg_k K ≤ 4`. There is no condition on `k` or `K`. -/
theorem weakPrincipalizationFourModel_of_kernel (hK1 : WeakPrincipalizationFour k)
    (htr : Algebra.trdeg k K ≤ 4) : WeakPrincipalizationFourModel k K :=
  weakPrincipalizationFourModel_of_nagata (nagataCompactification k K) hK1 htr

/-- **Theorems A and B of the research note k5.** Let `k` be an arbitrary field. K1 over `k` and K2 in the projective form for `K/k` give the conclusion of Target T8 for each model `M` of `K/k` whose valuations have local uniformization. -/
theorem patchFour_conclusion_of_kernelsProj (hK1 : WeakPrincipalizationFour k)
    (hK2 : KernelTwoProj k K) (htr : Algebra.trdeg k K ≤ 4) {M : Set (Subalgebra k K)}
    (hM : IsModel k M)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V M → HasLocalUniformization k V) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W :=
  patchFour_conclusion_of_kernelsProj_of_nagata hK1 hK2 (nagataCompactification k K) htr hM hLU

/-- **Relative compactification** (Volume 9, Proposition 12.14.11). Let `X` be a complete normal model, and let `W₀` be a model with integrally closed charts that dominates `X`. There is a complete normal model `W` that dominates `X` and has the same local rings as `W₀` at each valuation with a center on `W₀`. -/
theorem exists_relativeCompletion {X W₀ : Set (Subalgebra k K)} (hX : IsCompleteNormalModel k X)
    (hW₀ : IsModel k W₀) (hnorm : ∀ A ∈ W₀, IsIntegrallyClosed A)
    (hdom : ModelDominates W₀ X) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W X ∧
      ∀ V : ValuationSubring K, HasCenterOn V W₀ → ∀ C ∈ W, ∀ A ∈ W₀,
        (∀ c : C, (c : K) ∈ V) → (∀ a : A, (a : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V A :=
  T8RelativeNagata.exists_relativeCompletion (nagataCompactification k K) hX hW₀ hnorm hdom

/-- The relative compactification with the conclusion `HasLocalRingsIn W₀ W`. -/
theorem exists_relativeCompletion_hasLocalRingsIn {X W₀ : Set (Subalgebra k K)}
    (hX : IsCompleteNormalModel k X) (hW₀ : IsModel k W₀)
    (hnorm : ∀ A ∈ W₀, IsIntegrallyClosed A) (hdom : ModelDominates W₀ X) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W X ∧
      HasLocalRingsIn W₀ W :=
  T8RelativeNagata.exists_relativeCompletion_hasLocalRingsIn (nagataCompactification k K) hX hW₀
    hnorm hdom

end OneField

/-! ### Target T8 over algebraically closed fields -/

/-- **The bridge S5b** is true: the scheme form of K1 gives its form in the language of models. -/
theorem weakPrincipalizationModelBridge {p : ℕ} : WeakPrincipalizationModelBridge.{u} p :=
  weakPrincipalizationModelBridge_of_nagata (nagataCompactificationFour p)

/-- **Target T8 for one model over algebraically closed fields.** The kernel K1 and the kernel K2 in the projective form give `PatchFourAlgClosed p`. There is no other hypothesis. -/
theorem patchFourAlgClosed_of_kernels {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hK2 : KernelTwoFourProj.{u} p) : PatchFourAlgClosed.{u} p :=
  patchFourAlgClosed_of_kernelsProj_of_nagata hK1 hK2 (nagataCompactificationFour p)

/-- **Target T8 for two models over algebraically closed fields.** The kernel K1 and the kernel K2 in the projective form give `TwoModelsFourAlgClosed p`. There is no other hypothesis. -/
theorem twoModelsFourAlgClosed_of_kernels {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hK2 : KernelTwoFourProj.{u} p) : TwoModelsFourAlgClosed.{u} p :=
  twoModelsFourAlgClosed_of_kernelsProj_of_nagata hK1 hK2 (nagataCompactificationFour p)

/-- Box E8 (Volume 9, Proposition 12.1.7): `Fund_4` gives `PatchFourAlgClosed p`. This is `T8Completion.patchFourAlgClosed_of_fundamentalTheoremInDim_of_nagata` with the theorem of Nagata of file L13. -/
theorem patchFourAlgClosed_of_fundamentalTheoremInDim {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4) : PatchFourAlgClosed.{u} p :=
  T8Completion.patchFourAlgClosed_of_fundamentalTheoremInDim_of_nagata hF
    fun k K _ _ _ _ => nagataCompactification k K

/-- `Fund_4` gives `TwoModelsFourAlgClosed p`. This is `T8Completion.twoModelsFourAlgClosed_of_fundamentalTheoremInDim'` with the theorem of Nagata of file L13. -/
theorem twoModelsFourAlgClosed_of_fundamentalTheoremInDim {p : ℕ}
    (hF : FundamentalTheoremInDim.{u} p 4) : TwoModelsFourAlgClosed.{u} p :=
  T8Completion.twoModelsFourAlgClosed_of_fundamentalTheoremInDim' hF
    fun k K _ _ _ _ => nagataCompactification k K

/-! ### Target T8 over every field -/

/-- **Target T8 over every field (Corollary A+B of the research note k5).** K1 and K2 in the projective form over every field of characteristic `p` give `PatchFour p`. There is no other hypothesis. -/
theorem patchFour_of_kernelsProj_allFields {p : ℕ} (hK1 : WeakPrincipalizationFourAllFields.{u} p)
    (hK2 : KernelTwoFourProjAllFields.{u} p) : PatchFour.{u} p :=
  patchFour_of_kernelsProj_of_nagata_allFields hK1 hK2 (nagataCompactificationFourAllFields p)

/-- **The box K5 from the kernels over every field.** K1 and K2 in the projective form over every field of characteristic `p` give `PatchFourOfAlgClosed p`. There is no other hypothesis. -/
theorem patchFourOfAlgClosed_of_kernelsProj_allFields {p : ℕ}
    (hK1 : WeakPrincipalizationFourAllFields.{u} p) (hK2 : KernelTwoFourProjAllFields.{u} p) :
    PatchFourOfAlgClosed.{u} p :=
  patchFourOfAlgClosed_of_kernelsProj_of_nagata_allFields hK1 hK2
    (nagataCompactificationFourAllFields p)

end Singularity.T8BridgeNagataFree
