/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8LemmaSixModel
import Singularity.Valuation.T8BridgeProj
import Singularity.Algebra.RegularUFD

/-!
# The local rings of a regular model are factorial

This file is a part of the Lean work on Target T8 (milestone S16, issue #686). It removes the
named hypothesis `Singularity.T8LemmaSixModel.RegularLocalUFD` of step B3 of the plan for the
projective bridge. This hypothesis says that each regular local ring of an affine model of `K/k`
is factorial. It is the theorem of Auslander and Buchsbaum ([Mat89, Theorem 20.3]), which
`Singularity.Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing` proves. Thus the projective
bridge of step B7 (`Singularity.T8BridgeProj`) holds with no named hypothesis.
Volume 1, Section 1.3 of the handbook states this theorem without proof (node SG00000023).

## Main results

* `regularLocalUFD`: the statement `RegularLocalUFD k K` is true.
* `uniqueFactorizationMonoid_localSubalgebra_of_isRegularModel`: the local rings of a regular
  model at the centers of the valuations are factorial.
* `lemmaSix_model_of_isRegularModel`: Lemma 12.7.6 of Volume 9 of the handbook for a regular
  model, with no named hypothesis.
* `weakPrincipalizationProjBridge`: the projective bridge
  `Singularity.T8KernelsQP.WeakPrincipalizationProjBridge k K` for a function field `K` of
  dimension 4 over `k`, with no named hypothesis (step B7 of the plan for the bridge).
* `weakPrincipalizationProjBridgeFour`: the same statement over each field of characteristic `p`.
* `patchFour_of_kernelOneTwo_allFields`: the kernels K1 and K2 over each field of
  characteristic `p` give `PatchFour p`. The bridge and `RegularLocalUFD` are not hypotheses.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
* The handbook, Volume 9, Lemma 12.7.6 and Theorem 12.7.13.
-/

universe u

namespace Singularity.T8RegularLocalUFD

open T8Statements T8Models T8Reductions T8Compactness T8CompactnessIdeal T8Nagata
  T8BlowupModelScale T8TraceIdeal T8TraceIdealFactorial T8ModelGlue T8LemmaSixModel

/-- **The theorem of Auslander and Buchsbaum for the charts of models.** For each affine model
`A` of `K/k` and each prime `P` of `A`, if the local ring `A_P` is regular, then it is
factorial. -/
theorem regularLocalUFD (k K : Type u) [Field k] [Field K] [Algebra k K] : RegularLocalUFD k K :=
  fun _ _ P hP => by
    have := hP
    exact Singularity.Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing
      (Localization.AtPrime P.asIdeal)

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The local rings of a regular model at the centers of the valuations are factorial. -/
theorem uniqueFactorizationMonoid_localSubalgebra_of_isRegularModel {U : Set (Subalgebra k K)}
    (hU : IsModel k U) (hreg : IsRegularModel U) (V : ValuationSubring K) {C : Subalgebra k K}
    (hC : C ∈ U) (h : ∀ c : C, (c : K) ∈ V) :
    UniqueFactorizationMonoid (localSubalgebra C (centerPoint V C h)) :=
  uniqueFactorizationMonoid_localSubalgebra (regularLocalUFD k K) hU hreg V hC h

/-- **Lemma 12.7.6 for regular models.** Let `U` be a regular model and let `T ⊆ K` be finite
with a nonzero element. Let `J` be the trace ideal sheaf `C ↦ traceGens C T` of `T` on `U`. Then:
1. `J` is an ideal sheaf on `U`, and `J C ⊆ C` for each chart `C`;
2. the blowup of `U` along `J` and the blowup `extendModel U T` of `U` along `T` have the same
   local rings;
3. `V(J)` is in the non-principal locus of `T`: where `T` is principal at the center of `V` on
   `C`, the ideal of `J` is the unit ideal. -/
theorem lemmaSix_model_of_isRegularModel {U : Set (Subalgebra k K)} (hU : IsModel k U)
    (hreg : IsRegularModel U) {T : Finset K} {t₀ : K} (ht₀ : t₀ ∈ T) (ht0 : t₀ ≠ 0) :
    (IsIdealSheaf U (fun C => traceGens C T) ∧ ∀ C ∈ U, ∀ x ∈ traceGens C T, x ∈ C) ∧
      (HasLocalRingsIn (blowupModel U fun C => traceGens C T) (extendModel U T) ∧
        HasLocalRingsIn (extendModel U T) (blowupModel U fun C => traceGens C T)) ∧
      ∀ V : ValuationSubring K, ∀ C ∈ U, (∀ c : C, (c : K) ∈ V) →
        IsPrincipalAtCenter V C T → (1 : K) ∈ spanAt V C (traceGens C T) :=
  lemmaSix_model_of_regularLocalUFD (regularLocalUFD k K) hU hreg ht₀ ht0

/-! ### The projective bridge with no named hypothesis -/

/-- **The projective bridge.** Let `K` have dimension 4 over `k`. Then the kernel K1 over `k`
gives its model form. This is `T8BridgeProj.weakPrincipalizationProjBridge_of_regularLocalUFD`
with `regularLocalUFD`. -/
theorem weakPrincipalizationProjBridge (htr : Algebra.trdeg k K = 4) :
    T8KernelsQP.WeakPrincipalizationProjBridge k K :=
  T8BridgeProj.weakPrincipalizationProjBridge_of_regularLocalUFD (regularLocalUFD k K) htr

/-- **The projective bridge in dimension 4.** The projective bridge holds for each function field
of dimension 4 over each field of characteristic `p`. -/
theorem weakPrincipalizationProjBridgeFour (p : ℕ) :
    T8KernelsQP.WeakPrincipalizationProjBridgeFour.{u} p :=
  T8BridgeProj.weakPrincipalizationProjBridgeFour_of_regularLocalUFD
    fun k K _ _ _ _ _ _ => regularLocalUFD k K

/-- **Target T8 over every field from the kernels K1 and K2.** The kernels K1 and K2 over each
field of characteristic `p` give `PatchFour p`. The projective bridge and `RegularLocalUFD` are
theorems here. -/
theorem patchFour_of_kernelOneTwo_allFields {p : ℕ}
    (hK1 : WeakPrincipalizationFourQPAllFields.{u} p)
    (hK2 : T8KernelsQP.KernelTwoFourProjectiveAllFields.{u} p) : T8Statements.PatchFour.{u} p :=
  T8KernelsQP.patchFour_of_kernelsQP_allFields hK1 (weakPrincipalizationProjBridgeFour p) hK2

end Singularity.T8RegularLocalUFD
