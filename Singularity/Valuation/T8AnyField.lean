/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Bridge

/-!
# Target T8 over every field

This file is a part of the Lean work on Target T8 of milestone S16 (#686). It shows that the route of patching for Target T8 works over every field, and not only over the algebraically closed fields. This is Theorems A and B of the research note k5 on the boxes K4 and K5.

The theorems `T8Completion.patchFour_conclusion_of_fundamentalPair'`, `T8RemovalModel.fundamentalPair_of_kernelTwoProj`, `T8RemovalModel.removalStepProj_of_model` and `T8Bridge.weakPrincipalizationFourModel_of_nagata` are stated for an arbitrary field `k`. Only the outer statements `T8RemovalModel.KernelTwoFourProj`, `T8Bridge.NagataCompactificationFour` and `T8Reductions.PatchFourAlgClosed` add the condition that `k` is algebraically closed. The kernel K1, `WeakPrincipalizationFour k`, is already stated for each field. So K1 and K2 over every field of characteristic `p`, together with the theorem of Nagata over every field of characteristic `p`, give `T8Statements.PatchFour p`. They give it directly over each field, with no descent from the algebraic closure.

The box K5 of #686 asks for the step from `PatchFourAlgClosed p` to `PatchFour p`. The statement `PatchFourOfAlgClosed p` is this step. The kernels over every field and the theorem of Nagata give it, because they give `PatchFour p` with no hypothesis on the algebraically closed fields.

The theorems of this file use the kernel K2 in the form `T8RemovalModel.KernelTwoProj`, with complete models `V_0` and `V_1`. This form implies `RegChow_4` (#900), so it asks for more than the handbook. The file `Singularity/Valuation/T8KernelsQP.lean` gives the faithful form: `T8KernelsQP.patchFour_of_kernelsQP_allFields` and `T8KernelsQP.patchFourAlgClosed_of_kernelsQP` prove Target T8 from K1 in the form `WeakPrincipalizationFourQP` (Definition 12.7.10), K2 in the form `T8KernelsQP.KernelTwoProjective` (Conjecture 12.8.19) and the projective bridge, with no theorem of Nagata.

The theorem of Nagata over every field is known ([Nag62], [Con07, Theorem 4.1]). Box E9n of #686 proves it in Lean for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. Here it is the named hypothesis `NagataCompactificationFourAllFields p`.

## Main definitions

* `WeakPrincipalizationFourAllFields p`: the kernel K1 over every field of characteristic `p`.
* `KernelTwoFourProjAllFields p`: the kernel K2 in the projective form over every field of characteristic `p`.
* `NagataCompactificationFourAllFields p`: the theorem of Nagata over every field of characteristic `p`.
* `PatchFourOfAlgClosed p`: the box K5 in the language of models.

## Main results

* `patchFour_conclusion_of_kernelsProj_of_nagata`: the conclusion of Target T8 for one model over one arbitrary field.
* `patchFour_of_kernelsProj_of_nagata_allFields`: the kernels over every field and Nagata give `PatchFour p`.
* `patchFourOfAlgClosed_of_kernelsProj_of_nagata_allFields`: the same hypotheses give the box K5.

## References

* [CP19] V. Cossart, O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019), Proposition 4.6: the same route in dimension 3, over the base itself.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962).
* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007).
* The handbook, Volume 9, Proposition 12.1.7, Theorem 12.7.13 and Section 12.13.
-/

universe u

namespace Singularity.T8AnyField

open T8Statements T8Reductions T8Completion T8RemovalModel T8Bridge

/-! ### One field -/

section OneField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Theorems A and B of the research note k5.** Let `k` be an arbitrary field. K1 over `k`, K2 in the projective form for `K/k` and the theorem of Nagata for `K/k` give the conclusion of Target T8 for each model `M` of `K/k` whose valuations have local uniformization. There is no condition that `k` is algebraically closed. -/
theorem patchFour_conclusion_of_kernelsProj_of_nagata
    (hK1 : WeakPrincipalizationFour k) (hK2 : KernelTwoProj k K)
    (hN : NagataCompactification k K) (htr : Algebra.trdeg k K ≤ 4)
    {M : Set (Subalgebra k K)} (hM : IsModel k M)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V M → HasLocalUniformization k V) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W M ∧ IsRegularModel W :=
  patchFour_conclusion_of_fundamentalPair'
    (fundamentalPair_of_kernelTwoProj
      (removalStepProj_of_model (weakPrincipalizationFourModel_of_nagata hN hK1 htr)) hK2)
    hM fun V hV => by simpa using hLU V hV ∅ (by simp)

end OneField

/-! ### The kernels over every field -/

/-- The kernel K1 (`WeakPrincipalizationFour`) over every field of characteristic `p`, and not only over the algebraically closed fields. This statement is open. -/
def WeakPrincipalizationFourAllFields (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], WeakPrincipalizationFour k

/-- The kernel K2 in the projective form (`KernelTwoProj`) for each function field of dimension 4 over each field of characteristic `p`, and not only over the algebraically closed fields. This statement is open. -/
def KernelTwoFourProjAllFields (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → KernelTwoProj k K

/-- The theorem of Nagata on compactification (`NagataCompactification`) for each function field of dimension 4 over each field of characteristic `p`.

This is a known theorem ([Nag62], [Con07, Theorem 4.1]), and not a gap in the proof. Box E9n proves it for models of Zariski. It is a hypothesis of the theorems below. -/
def NagataCompactificationFourAllFields (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → NagataCompactification k K

/-- K1 over every field gives K1 over the algebraically closed fields, in the form of the hypothesis of `T8Bridge.patchFourAlgClosed_of_kernelsProj_of_nagata`. -/
theorem weakPrincipalizationFour_algClosed_of_allFields {p : ℕ}
    (h : WeakPrincipalizationFourAllFields.{u} p) :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k :=
  fun k _ _ _ => h k

/-- K2 in the projective form over every field gives `KernelTwoFourProj p`. -/
theorem kernelTwoFourProj_of_allFields {p : ℕ} (h : KernelTwoFourProjAllFields.{u} p) :
    KernelTwoFourProj.{u} p :=
  fun k K _ _ _ _ _ hK htr => h k K hK htr

/-- The theorem of Nagata over every field gives `NagataCompactificationFour p`. -/
theorem nagataCompactificationFour_of_allFields {p : ℕ}
    (h : NagataCompactificationFourAllFields.{u} p) : NagataCompactificationFour.{u} p :=
  fun k K _ _ _ _ _ hK htr => h k K hK htr

/-! ### Target T8 over every field and the box K5 -/

/-- **Target T8 over every field (Corollary A+B of the research note k5).** K1 and K2 in the projective form over every field of characteristic `p`, and the theorem of Nagata over every field of characteristic `p`, give `PatchFour p`. The proof works over each field directly. It does not use the algebraic closure, so it does not need the box K5. -/
theorem patchFour_of_kernelsProj_of_nagata_allFields {p : ℕ}
    (hK1 : WeakPrincipalizationFourAllFields.{u} p) (hK2 : KernelTwoFourProjAllFields.{u} p)
    (hN : NagataCompactificationFourAllFields.{u} p) : PatchFour.{u} p := by
  intro k K _ _ _ _ hK htr M hM hLU
  exact patchFour_conclusion_of_kernelsProj_of_nagata (hK1 k) (hK2 k K hK htr)
    (hN k K hK htr) htr.le hM hLU

/-- The box K5 of #686 in the language of models: Target T8 over the algebraically closed fields of characteristic `p` gives Target T8 over every field of characteristic `p`. This is the form of Conjecture 12.13.2 of Volume 9 for the models of Zariski. As a descent statement it is open. -/
def PatchFourOfAlgClosed (p : ℕ) : Prop :=
  PatchFourAlgClosed.{u} p → PatchFour.{u} p

/-- **The box K5 from the kernels over every field.** K1 and K2 in the projective form over every field of characteristic `p` and the theorem of Nagata over every field of characteristic `p` give `PatchFourOfAlgClosed p`. They give `PatchFour p` directly, so the hypothesis `PatchFourAlgClosed p` is not used. -/
theorem patchFourOfAlgClosed_of_kernelsProj_of_nagata_allFields {p : ℕ}
    (hK1 : WeakPrincipalizationFourAllFields.{u} p) (hK2 : KernelTwoFourProjAllFields.{u} p)
    (hN : NagataCompactificationFourAllFields.{u} p) : PatchFourOfAlgClosed.{u} p :=
  fun _ => patchFour_of_kernelsProj_of_nagata_allFields hK1 hK2 hN

end Singularity.T8AnyField
