/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8BridgeModel

/-!
# The bridge from the scheme form of K1 to the model form

This file is a part of the Lean work on Target T8. It proves the final assembly of box S5b of milestone S16 (#686). This is Theorem 12.14.14 of Volume 9 of the handbook: the theorem of Nagata and the scheme form of the kernel K1 give its form in the language of models.

Let `X` be a complete normal model, let `U` be a regular model with its local rings in `X`, and let `F ⊆ K` be a finite set with a nonzero element. The file `Singularity/Valuation/T8BridgeModel.lean` gives a model `W_U` over `U` from K1 (`T8BridgeModel.exists_bridgeModel`). The local rings of `W_U` are the local rings of `U` at each center where `F` is principal. A center outside the closure `Z` of the non-principal locus is such a center, since a center in the non-principal locus is in `Z`. So `W_U` is an isomorphism outside `Z`, and the gluing step `T8BridgeGlue.weakPrincipalizationFourModel_conclusion_of_glue` gives the conclusion of `T8RemovalModel.WeakPrincipalizationFourModel`.

The theorem `weakPrincipalizationFourModel_of_nagata` needs neither that `k` is algebraically closed nor that `K` is a function field. It needs `trdeg_k K ≤ 4`.

## Main definitions

* `NagataCompactificationFour p`: the theorem of Nagata for the function fields of dimension 4 over the algebraically closed fields of characteristic `p`.

## Main results

* `weakPrincipalizationFourModel_of_nagata`: Nagata and K1 give the model form of K1.
* `weakPrincipalizationModelBridge_of_nagata`: Nagata gives the bridge `T8RemovalModel.WeakPrincipalizationModelBridge`.
* `patchFourAlgClosed_of_kernelsProj_of_nagata`, `twoModelsFourAlgClosed_of_kernelsProj_of_nagata`: K1, K2 in the projective form and Nagata give Target T8 over algebraically closed fields, with no bridge hypothesis.

## References

* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962).
* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007).
* The handbook, Volume 9, Theorem 12.14.14 and Corollary 12.1.13.
-/

universe u

namespace Singularity.T8Bridge

open T8Statements T8Reductions T8FundamentalRoute T8Completion T8CompactnessIdeal T8RemovalModel
  T8BridgeGlue T8BridgeModel

/-! ### The model form of K1 -/

section Model

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Theorem 12.14.14 of Volume 9.** The theorem of Nagata and the kernel K1 over `k` give the form of K1 in the language of models, for `trdeg_k K ≤ 4`. -/
theorem weakPrincipalizationFourModel_of_nagata (hN : NagataCompactification k K)
    (hK1 : WeakPrincipalizationFour k) (htr : Algebra.trdeg k K ≤ 4) :
    WeakPrincipalizationFourModel k K := by
  intro X U F hX hU hUX hUreg hF
  obtain ⟨W, hW, hWic, hWdom, hWreg, hiso⟩ := exists_bridgeModel hK1 htr hU hUreg hF
  refine weakPrincipalizationFourModel_conclusion_of_glue hN hX hU hUX hF hW hWic hWdom hWreg ?_
  intro V hV hnot C hC B hB hCV hBV
  refine hiso V (fun A hA hAV => ?_) C hC B hB hCV hBV
  -- A center on `U` where `F` is not principal is in the closure `Z`.
  by_contra hA'
  obtain ⟨D, hD, hDV⟩ := hX.2.2.1 V (algebraMap_mem_of_hasCenterOn hV)
  exact hnot ⟨V, ⟨A, hA, hAV, hA'⟩, D, hD, D, hD, hDV, hDV, subset_rfl⟩

end Model

/-! ### The bridge and Target T8 -/

section Bridge

/-- The theorem of Nagata on compactification (`T8Completion.NagataCompactification`) for each function field of dimension 4 over each algebraically closed field of characteristic `p`.

This is a known theorem ([Nag62], [Con07, Theorem 4.1]). Box E9n proves it in Lean for models of Zariski, after P. Vojta, arXiv 0706.1907 (`T8BridgeNagataFree.nagataCompactificationFour`). The theorems below take it as a hypothesis, and `T8BridgeNagataFree` gives their forms with no hypothesis of Nagata. -/
def NagataCompactificationFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → NagataCompactification k K

/-- **The bridge S5b.** The theorem of Nagata gives the bridge from the scheme form of K1 to its form in the language of models. -/
theorem weakPrincipalizationModelBridge_of_nagata {p : ℕ}
    (hN : NagataCompactificationFour.{u} p) : WeakPrincipalizationModelBridge.{u} p :=
  fun k K _ _ _ _ _ hK htr hK1 => weakPrincipalizationFourModel_of_nagata (hN k K hK htr) hK1 htr.le

/-- **Target T8 for one model over algebraically closed fields.** The kernel K1, the kernel K2 in the projective form and the theorem of Nagata give `PatchFourAlgClosed p`. There is no bridge hypothesis. -/
theorem patchFourAlgClosed_of_kernelsProj_of_nagata {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hK2 : KernelTwoFourProj.{u} p) (hN : NagataCompactificationFour.{u} p) :
    PatchFourAlgClosed.{u} p :=
  patchFourAlgClosed_of_kernelsProj hK1 (weakPrincipalizationModelBridge_of_nagata hN) hK2

/-- **Target T8 for two models over algebraically closed fields.** The kernel K1, the kernel K2 in the projective form and the theorem of Nagata give `TwoModelsFourAlgClosed p`. There is no bridge hypothesis. -/
theorem twoModelsFourAlgClosed_of_kernelsProj_of_nagata {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hK2 : KernelTwoFourProj.{u} p) (hN : NagataCompactificationFour.{u} p) :
    TwoModelsFourAlgClosed.{u} p :=
  twoModelsFourAlgClosed_of_kernelsProj hK1 (weakPrincipalizationModelBridge_of_nagata hN) hK2

end Bridge

end Singularity.T8Bridge
