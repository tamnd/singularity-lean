/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelsQP
import Singularity.Valuation.T8RegularLocus
import Singularity.Valuation.ZariskiRiemann

/-!
# The kernel K2 of Target T8 in method form

Target T8, milestone S16, issue #686. This file states the method forms of the kernel K2 of Section 12.19 of Volume 9 of the handbook, in the corrected form of the referee report on the research note on K2 in method form, and proves the parts of that section that are formal consequences of the statements in `Singularity/Valuation/T8KernelsQP.lean`.

The kernel K2 of `T8KernelsQP` (`KernelTwoProjective`) is existential over the pair `(V_2, V_3)`. The trivial pair `V_2 = V_3 = W`, with `W` from `Fund_4`, is a witness, so with Step 5 it is equivalent to `Fund_4` (`T8KernelsQP.kernelTwoProjective_iff`). A method form of K2 is universal over the data of Construction 12.7.11 and existential only over a repair `(V_2', V_3')` of the given data. The control on the repair decides what the statement says.

* The control (S): `V_2' → V_2` is an isomorphism over the regular locus of `V_2`, and over `β⁻¹(U_1)` the map `V_3' → V_3` is an isomorphism wherever `V_2' → V_2` is one. This is `KernelTwoMethodS`. In the handbook, the trivial pair is not a witness in general, because the fundamental locus of `V_2 ⇢ V_3` can meet the regular locus of `V_2` (Section 12.19). This is a remark on one example of the handbook, which is not in Lean, so it is not a theorem here.
* The control (W): the repair only preserves the regular loci. This is `KernelTwoMethodW`. It collapses: `Fund_4` gives it through the trivial pair (`kernelTwoMethodW_of_fundamentalPairProjective`).

## Main definitions

* `IsIsoAtCenter V M' M`: `M'` and `M` have the same local ring at the center of `V`. For all `V` with a regular center on `M`, this says that `M' → M` is an isomorphism over the regular locus of `M`.
* `CutkoskyDataExistsProjective k K`: each pair of projective normal models has projective data as in Construction 12.7.11.
* `KernelTwoMethodS k K`: K2 in method form with the control (S), for all data. Open.
* `KernelTwoMethodW k K`: K2 in method form with the control (W). It follows from `Fund_4`.
* `RegularPreservingLULocal k K ω`: `LU^reg_loc(ω)`. One open neighbourhood of `ω` in the Zariski-Riemann space, given by a projective normal model `M₁` on which `ω` has a regular center, is made regular by one regular-preserving modification of each projective normal model `M`.

## Main results

* `kernelTwoProjective_of_kernelTwoMethodS`, `fundamentalPairProjective_of_kernelTwoMethodS`: the S-form gives K2, and with Step 5 it gives `Fund_4`.
* `cutkoskyDataExistsProjective_of_fundamentalPairProjective`: `Fund_4` gives data, through the trivial pair.
* `kernelTwoMethodW_of_fundamentalPairProjective`, `kernelTwoMethodW_iff`: the W-form collapses. `Fund_4` gives it, and with data and Step 5 it is equivalent to `Fund_4`.
* `regularPreservingLULocal_of_fundamentalPairProjective`: `Fund_4` gives `LU^reg_loc(ω)` for each `ω` with a regular center on a projective normal model. This is one direction of the theorem of Section 12.19 that `Fund_4` is local on the Zariski-Riemann space.

## The choices

* The clause on `V_3` in `KernelTwoMethodS` is the (Loc3) form of the referee report. It asks for an isomorphism at the center on `V_3` of a valuation with a regular center on `V_1` (so the center lies in `β⁻¹(U_1)`) at which `V_2' → V_2` is an isomorphism. The research note asked for an isomorphism at the center of each valuation with a regular center on `V_2`, also outside `β⁻¹(U_1)`. The construction of the handbook does not control `V_3' → V_3` there, so that clause is not used.
* `KernelTwoMethodS` and `KernelTwoMethodW` assume that `V_0` and `V_1` are projective normal models, as `KernelTwoProjective` does. The structure `IsCutkoskyDataProjective` puts no condition on `V_0` and `V_1`.
* `KernelTwoMethodS` is universal over all projective data, not only over the strong pairs of Construction 12.7.11. So it is stronger than the core conjecture of Section 12.19. In the handbook it still follows from K1 and a projective resolution of normal projective 4-folds that is an isomorphism over the regular locus.
* The open sets of the Zariski-Riemann space are open sets of `ZariskiRiemann k K`, the space of `Singularity/Valuation/ZariskiRiemann.lean`.
* The converse of `regularPreservingLULocal_of_fundamentalPairProjective` needs the quasi-compactness of the regular locus of a model in the Zariski-Riemann space, a projective normal model that dominates two projective normal models, and an iteration. It is not stated here.

## References

* The handbook, Volume 9: Section 12.19 (K2 in method form), Definition 12.6.1 (`Fund_4`), Construction 12.7.11, Definition 12.7.12 (the condition (A^w)), Theorem 12.7.13 and Proposition 3.67.3.
-/

universe u

namespace Singularity.T8KernelTwoMethod

open T8Statements T8Models T8Reductions T8FundamentalRoute T8RemovalModel T8KernelTwoTrivial
  T8KernelsQP T8RegularLocus

/-! ### Definitions -/

section Definitions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The models `M'` and `M` have the same local ring at the center of `V`: for each chart `C` of `M'` and each chart `D` of `M` that `V` contains, the local rings of `C` and `D` at the center of `V` are equal. This is the last clause of `RemovalStepProjective`. If `M'` dominates the normal model `M`, and this holds for each `V` with a regular center on `M`, then `M' → M` is an isomorphism over the regular locus of `M` (Section 12.19 of Volume 9). -/
def IsIsoAtCenter (V : ValuationSubring K) (M' M : Set (Subalgebra k K)) : Prop :=
  ∀ C ∈ M', ∀ D ∈ M, (∀ c : C, (c : K) ∈ V) → (∀ d : D, (d : K) ∈ V) →
    centerLocalRing V C = centerLocalRing V D

variable (k K) in
/-- **The existence of projective data.** For each pair of projective normal models `V_0` and `V_1`, there are projective normal models `V_2` and `V_3` as in Construction 12.7.11 of Volume 9. In the handbook this follows from K1 (Construction 12.7.11). It also follows from `Fund_4` through the trivial pair (`cutkoskyDataExistsProjective_of_fundamentalPairProjective`). The project has no proof from K1. -/
def CutkoskyDataExistsProjective : Prop :=
  ∀ V₀ V₁ : Set (Subalgebra k K),
    IsCompleteNormalModel k V₀ → (∃ T : Finset K, IsProjectiveNormal k V₀ T) →
    IsCompleteNormalModel k V₁ → (∃ T : Finset K, IsProjectiveNormal k V₁ T) →
    ∃ V₂ V₃ : Set (Subalgebra k K), IsCutkoskyDataProjective V₀ V₁ V₂ V₃

variable (k K) in
/-- **K2 in method form with the control (S)** (Section 12.19 of Volume 9). Let `V_0` and `V_1` be projective normal models, and let `V_2` and `V_3` be projective data as in Construction 12.7.11. Then there is a repair: projective data `V_2'` and `V_3'` for the same `V_0` and `V_1` that satisfy (A^w) for the set of all valuations, with `V_2'` over `V_2` and `V_3'` over `V_3`, such that these hold.

* `V_2' → V_2` is an isomorphism over the regular locus of `V_2`: it is an isomorphism at the center of each valuation with a regular center on `V_2`.
* Over `β⁻¹(U_1)`, the map `V_3' → V_3` is an isomorphism wherever `V_2' → V_2` is one: let `V` have a regular center on `V_1`, and let `V_2' → V_2` be an isomorphism at the center of `V`. Then `V_3' → V_3` is an isomorphism at the center of `V`.

This is the all-pairs form of the S-form, not the core conjecture of Section 12.19, which is only about the strong pairs of Construction 12.7.11. It is open. With K1 it gives `Fund_4` (`fundamentalPairProjective_of_kernelTwoMethodS`). In the handbook it follows from K1 and a projective resolution of normal projective 4-folds that is an isomorphism over the regular locus. The trivial pair is not a witness in general: for one strong pair of the handbook, every repair as above keeps the part of the fundamental locus of `V_2 ⇢ V_3` that lies in the regular locus of `V_2`. It is not known whether `Fund_4` alone gives this statement. -/
def KernelTwoMethodS : Prop :=
  ∀ V₀ V₁ V₂ V₃ : Set (Subalgebra k K),
    IsCompleteNormalModel k V₀ → (∃ T : Finset K, IsProjectiveNormal k V₀ T) →
    IsCompleteNormalModel k V₁ → (∃ T : Finset K, IsProjectiveNormal k V₁ T) →
    IsCutkoskyDataProjective V₀ V₁ V₂ V₃ →
    ∃ V₂' V₃' : Set (Subalgebra k K), IsCutkoskyDataProjective V₀ V₁ V₂' V₃' ∧
      ModelDominates V₂' V₂ ∧ ModelDominates V₃' V₃ ∧
      WeakPatchingCondition V₀ V₁ V₂' V₃' Set.univ ∧
      (∀ V : ValuationSubring K, HasRegularCenterOn V V₂ → IsIsoAtCenter V V₂' V₂) ∧
      (∀ V : ValuationSubring K, HasRegularCenterOn V V₁ →
        IsIsoAtCenter V V₂' V₂ → IsIsoAtCenter V V₃' V₃)

variable (k K) in
/-- **K2 in method form with the control (W)** (Section 12.19 of Volume 9). As `KernelTwoMethodS`, but the repair only has to preserve the regular loci: each valuation with a regular center on `V_2` has a regular center on `V_2'`, and each valuation with a regular center on `V_3` has a regular center on `V_3'`. This form collapses: `Fund_4` gives it through the trivial pair (`kernelTwoMethodW_of_fundamentalPairProjective`). -/
def KernelTwoMethodW : Prop :=
  ∀ V₀ V₁ V₂ V₃ : Set (Subalgebra k K),
    IsCompleteNormalModel k V₀ → (∃ T : Finset K, IsProjectiveNormal k V₀ T) →
    IsCompleteNormalModel k V₁ → (∃ T : Finset K, IsProjectiveNormal k V₁ T) →
    IsCutkoskyDataProjective V₀ V₁ V₂ V₃ →
    ∃ V₂' V₃' : Set (Subalgebra k K), IsCutkoskyDataProjective V₀ V₁ V₂' V₃' ∧
      ModelDominates V₂' V₂ ∧ ModelDominates V₃' V₃ ∧
      WeakPatchingCondition V₀ V₁ V₂' V₃' Set.univ ∧
      (∀ V : ValuationSubring K, HasRegularCenterOn V V₂ → HasRegularCenterOn V V₂') ∧
      (∀ V : ValuationSubring K, HasRegularCenterOn V V₃ → HasRegularCenterOn V V₃')

variable (k K) in
/-- **`LU^reg_loc(ω)`** (Section 12.19 of Volume 9). There are a projective normal model `M₁` on which `ω` has a regular center and a set `𝒩` of valuations with these properties.

* `ω ∈ 𝒩`, each member of `𝒩` has a regular center on `M₁`, and `𝒩` is open in the Zariski-Riemann space `ZR(K/k)`.
* For each projective normal model `M` there is a projective normal model `M'` that dominates `M`, such that each valuation with a regular center on `M` has a regular center on `M'`, and each member of `𝒩` has a regular center on `M'`.

The local uniformization `LU^reg(ω)` gives, for each `M`, a modification that makes a neighbourhood of `ω` regular, and this neighbourhood depends on `M`. Here one neighbourhood works for all `M`. -/
def RegularPreservingLULocal (ω : ValuationSubring K) : Prop :=
  ∃ M₁ : Set (Subalgebra k K), IsCompleteNormalModel k M₁ ∧
    (∃ T : Finset K, IsProjectiveNormal k M₁ T) ∧ HasRegularCenterOn ω M₁ ∧
    ∃ 𝒩 : Set (ValuationSubring K), ω ∈ 𝒩 ∧
      (∀ V ∈ 𝒩, HasRegularCenterOn V M₁) ∧
      IsOpen {w : ZariskiRiemann k K | w.toValuationSubring ∈ 𝒩} ∧
      ∀ M : Set (Subalgebra k K), IsCompleteNormalModel k M →
        (∃ T : Finset K, IsProjectiveNormal k M T) →
        ∃ M' : Set (Subalgebra k K), IsCompleteNormalModel k M' ∧
          (∃ T : Finset K, IsProjectiveNormal k M' T) ∧ ModelDominates M' M ∧
          (∀ V : ValuationSubring K, HasRegularCenterOn V M → HasRegularCenterOn V M') ∧
          ∀ V ∈ 𝒩, HasRegularCenterOn V M'

end Definitions

/-! ### The S-form gives `Fund_4` -/

section MethodS

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **The S-form gives K2** (Section 12.19 of Volume 9). If data exist for each pair of projective normal models, then `KernelTwoMethodS` gives `KernelTwoProjective`: forget the controls on the repair and keep the repaired data and (A^w). -/
theorem kernelTwoProjective_of_kernelTwoMethodS (hD : CutkoskyDataExistsProjective k K)
    (h : KernelTwoMethodS k K) : KernelTwoProjective k K := by
  intro V₀ V₁ h₀ h₀p h₁ h₁p
  obtain ⟨V₂, V₃, hdat⟩ := hD V₀ V₁ h₀ h₀p h₁ h₁p
  obtain ⟨V₂', V₃', hdat', -, -, hA, -, -⟩ := h V₀ V₁ V₂ V₃ h₀ h₀p h₁ h₁p hdat
  exact ⟨V₂', V₃', hdat', hA⟩

/-- **The S-form gives `Fund_4`** (Section 12.19 of Volume 9). Data for each pair, Step 5 in the projective form and `KernelTwoMethodS` give `FundamentalPairProjective`. In the handbook, the data (Construction 12.7.11) and Step 5 both come from K1. -/
theorem fundamentalPairProjective_of_kernelTwoMethodS (hD : CutkoskyDataExistsProjective k K)
    (hR : RemovalStepProjective k K) (h : KernelTwoMethodS k K) :
    FundamentalPairProjective k K :=
  (kernelTwoProjective_iff hR).mp (kernelTwoProjective_of_kernelTwoMethodS hD h)

/-- `Fund_4` gives projective data for each pair, through the trivial pair `V_2 = V_3 = W`. -/
theorem cutkoskyDataExistsProjective_of_fundamentalPairProjective
    (h : FundamentalPairProjective k K) : CutkoskyDataExistsProjective k K := by
  intro V₀ V₁ h₀ h₀p h₁ h₁p
  obtain ⟨W, hW, hT, hW₀, hW₁, hreg⟩ := h V₀ V₁ h₀ h₀p h₁ h₁p
  exact ⟨W, W, ⟨isCutkoskyData_self hW hW₀ hW₁ hreg, hT, hT⟩⟩

end MethodS

/-! ### The W-form collapses -/

section MethodW

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **The W-form collapses** (Section 12.19 of Volume 9). `Fund_4` gives `KernelTwoMethodW`, with no use of K1. Let `V_2` and `V_3` be projective data for `V_0` and `V_1`. Apply `Fund_4` to `V_2` and `V_3`, and take the trivial pair `V_2' = V_3' = W`. A valuation with a regular center on `V_0` has one on `V_2`, and a valuation with a regular center on `V_1` has one on `V_3`, so `W` dominates `V_0` and `V_1` and is regular at their regular centers. The trivial pair satisfies (A^w) because the fundamental locus of `W ⇢ W` is empty. -/
theorem kernelTwoMethodW_of_fundamentalPairProjective (h : FundamentalPairProjective k K) :
    KernelTwoMethodW k K := by
  intro V₀ V₁ V₂ V₃ _ _ _ _ hdat
  obtain ⟨W, hW, hT, hW₂, hW₃, hreg⟩ :=
    h V₂ V₃ hdat.isCompleteNormalModel_two hdat.projective_two
      hdat.isCompleteNormalModel_three hdat.projective_three
  have hreg' : ∀ V : ValuationSubring K,
      HasRegularCenterOn V V₀ ∨ HasRegularCenterOn V V₁ → HasRegularCenterOn V W := by
    rintro V (hV | hV)
    · exact hreg V (Or.inl (hdat.regular_zero V hV))
    · exact hreg V (Or.inr (hdat.regular_one V hV).1)
  refine ⟨W, W, ⟨isCutkoskyData_self hW (modelDominates_trans hW₂ hdat.modelDominates_two_zero)
      (modelDominates_trans hW₃ hdat.modelDominates_three_one) hreg', hT, hT⟩, hW₂, hW₃,
    weakPatchingCondition_self hW (fun V hV => hreg' V (Or.inl hV)) Set.univ,
    fun V hV => hreg V (Or.inl hV), fun V hV => hreg V (Or.inr hV)⟩

/-- **The W-form is `Fund_4`** (Section 12.19 of Volume 9). With data for each pair and Step 5 in the projective form, `KernelTwoMethodW` is equivalent to `FundamentalPairProjective`. In the handbook both hypotheses come from K1, so given K1 the W-form says nothing beyond `Fund_4`. -/
theorem kernelTwoMethodW_iff (hD : CutkoskyDataExistsProjective k K)
    (hR : RemovalStepProjective k K) :
    KernelTwoMethodW k K ↔ FundamentalPairProjective k K := by
  refine ⟨fun h => (kernelTwoProjective_iff hR).mp ?_,
    kernelTwoMethodW_of_fundamentalPairProjective⟩
  intro V₀ V₁ h₀ h₀p h₁ h₁p
  obtain ⟨V₂, V₃, hdat⟩ := hD V₀ V₁ h₀ h₀p h₁ h₁p
  obtain ⟨V₂', V₃', hdat', -, -, hA, -, -⟩ := h V₀ V₁ V₂ V₃ h₀ h₀p h₁ h₁p hdat
  exact ⟨V₂', V₃', hdat', hA⟩

end MethodW

/-! ### `Fund_4` gives `LU^reg_loc` -/

section Local

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **`Fund_4` gives `LU^reg_loc`** (Section 12.19 of Volume 9, one direction of the theorem that `Fund_4` is local on the Zariski-Riemann space). Let `ω` have a regular center on a projective normal model `M₁`. Take for `𝒩` the set of the valuations with a regular center on `M₁`. It is open in `ZR(K/k)` (`T8RegularLocus.isOpen_setOf_hasRegularCenterOn_of_isModel`). For each projective normal model `M`, `Fund_4` for `M` and `M₁` gives a projective normal model `M'` that dominates `M`, preserves the regular centers on `M`, and is regular at the center of each member of `𝒩`. -/
theorem regularPreservingLULocal_of_fundamentalPairProjective (h : FundamentalPairProjective k K)
    {ω : ValuationSubring K} {M₁ : Set (Subalgebra k K)} (h₁ : IsCompleteNormalModel k M₁)
    (h₁p : ∃ T : Finset K, IsProjectiveNormal k M₁ T) (hω : HasRegularCenterOn ω M₁) :
    RegularPreservingLULocal k K ω := by
  refine ⟨M₁, h₁, h₁p, hω, {V | HasRegularCenterOn V M₁}, hω, fun V hV => hV,
    isOpen_setOf_hasRegularCenterOn_of_isModel (isModel_of_isCompleteNormalModel h₁),
    fun M hM hMp => ?_⟩
  obtain ⟨W, hW, hT, hWM, -, hreg⟩ := h M M₁ hM hMp h₁ h₁p
  exact ⟨W, hW, hT, hWM, fun V hV => hreg V (Or.inl hV), fun V hV => hreg V (Or.inr hV)⟩

end Local

end Singularity.T8KernelTwoMethod
