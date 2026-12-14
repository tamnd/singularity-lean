/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Proof
import Singularity.Valuation.T2CharZeroComplete
import Singularity.Valuation.T2CharZeroChain

/-!
# The Lean statements of Target T2 for `p = 0` and for each `p`

This file is part of the Lean work on Target T2 of the milestone HR2 (issue #580). Target T2 is the tame part of local uniformization in transcendence defect 1. The Lean statements are `Singularity.LocalUniformizationTameCorankOne p r` and `Singularity.PropertyMTameCorankOne p r` in `Singularity/Valuation/TameCorankOne.lean`, and the handbook statement is Volume 9, Theorem 5.1.1. The file `Singularity/Valuation/T2Proof.lean` proves the statements for `p ≠ 0`. This file proves them for `p = 0`, and so for each `p`.

## Main results

* `Singularity.T2CharZero.t2Hypotheses_zero`: the fourteen named hypotheses `Singularity.T2Assembly.T2Hypotheses 0 r` hold.
* `Singularity.T2CharZero.propertyMTameCorankOne_zero` and `Singularity.T2CharZero.localUniformizationTameCorankOne_zero`: for each `r`, `PropertyMTameCorankOne 0 r` and `LocalUniformizationTameCorankOne 0 r` hold.
* `Singularity.T2CharZero.propertyMTameCorankOne_all` and `Singularity.T2CharZero.localUniformizationTameCorankOne_all`: for each `p` and `r`, `PropertyMTameCorankOne p r` and `LocalUniformizationTameCorankOne p r` hold.

## The proof

Eight of the fourteen hypotheses are proved for each `p` in their own modules. The other six are proved for `p = 0` in `Singularity.Valuation.T2CharZeroMaximal`, `Singularity.Valuation.T2CharZeroComplete` and `Singularity.Valuation.T2CharZeroChain`. The key fact is that a henselian field of residue characteristic 0 is algebraically maximal. Then `Singularity.T2Assembly.propertyMTameCorankOne_of_hypotheses` gives the property M. Local uniformization follows from the property M (`Singularity.T2Proof.localUniformizationTameCorankOne_of_propertyMTameCorankOne`), so the statement of Target T1 is not used for `p = 0`.

## What is not proved

* The result is a result of this project. It has not been checked by a reader outside the project.
* Local uniformization of all valuations in dimension 4 or more is not proved.

## References

* The handbook, Volume 9, Theorem 5.1.1, Corollary 5.10.5 and Lemma 3.45.6.
-/

namespace Singularity

namespace T2CharZero

universe u

/-- **The hypotheses of Target T2 for `p = 0`** (Volume 9, Theorem 5.1.1 and Corollary 5.10.5 of the handbook). The fourteen named hypotheses `Singularity.T2Assembly.T2Hypotheses 0 r` hold. The fields `complete`, `chain`, `tame`, `perturb`, `change` and `finiteChainM` are proved for `p = 0` in this project. The other fields are proved for each `p`. -/
theorem t2Hypotheses_zero (r : ℕ) : T2Assembly.T2Hypotheses.{u} 0 r where
  pBasis := T2PBasis.pBasisExists_holds 0 r
  monomials := T2MonomialSection.monomialSection_holds 0 r
  complete := T2CharZeroComplete.completeChoice_zero r
  completeSupport := T2SupportSequence.completeSupport_holds 0 r
  chain := T2CharZeroChain.chainExists_zero r
  defect := T2CaseOneIrrational.defectStep_holds 0 r
  tame := T2CharZeroMaximal.tameDescent_zero r
  support := T2SupportSequence.supportSequence_holds 0 r
  perturb := T2CharZeroMaximal.perturbation_zero r
  change := T2CharZeroComplete.monomialChange_zero r
  rational := T2RationalSubfield.rationalSubfield_holds 0 r
  chainM := T2MonomialTransform.chainM_holds
  finiteChainM := T2CharZeroMaximal.finiteChainM_zero r
  transfer := T2Transfer.transfer_holds 0

/-- **The Lean statement of Target T2 for the property M, for `p = 0`.** For each `r`, the statement `Singularity.PropertyMTameCorankOne 0 r` holds. The proof is `Singularity.T2Assembly.propertyMTameCorankOne_of_hypotheses` with `t2Hypotheses_zero`. -/
theorem propertyMTameCorankOne_zero (r : ℕ) : PropertyMTameCorankOne.{u} 0 r :=
  T2Assembly.propertyMTameCorankOne_of_hypotheses (t2Hypotheses_zero r)

/-- **The Lean statement of Target T2 for local uniformization, for `p = 0`.** For each `r`, the statement `Singularity.LocalUniformizationTameCorankOne 0 r` holds. The proof is `Singularity.T2Proof.localUniformizationTameCorankOne_of_propertyMTameCorankOne` with `propertyMTameCorankOne_zero`. -/
theorem localUniformizationTameCorankOne_zero (r : ℕ) :
    LocalUniformizationTameCorankOne.{u} 0 r :=
  T2Proof.localUniformizationTameCorankOne_of_propertyMTameCorankOne (propertyMTameCorankOne_zero r)

/-- **The Lean statement of Target T2 for the property M, for each `p`.** For each `p` and `r`, the statement `Singularity.PropertyMTameCorankOne p r` holds. For `p = 0` this is `propertyMTameCorankOne_zero`, and for `p ≠ 0` it is `Singularity.T2Proof.propertyMTameCorankOne_of_ne_zero`. -/
theorem propertyMTameCorankOne_all (p r : ℕ) : PropertyMTameCorankOne.{u} p r := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact propertyMTameCorankOne_zero r
  · exact T2Proof.propertyMTameCorankOne_of_ne_zero p r hp

/-- **The Lean statement of Target T2 for local uniformization, for each `p`.** For each `p` and `r`, the statement `Singularity.LocalUniformizationTameCorankOne p r` holds. For `p = 0` this is `localUniformizationTameCorankOne_zero`, and for `p ≠ 0` it is `Singularity.T2Proof.localUniformizationTameCorankOne_of_ne_zero`. -/
theorem localUniformizationTameCorankOne_all (p r : ℕ) :
    LocalUniformizationTameCorankOne.{u} p r := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact localUniformizationTameCorankOne_zero r
  · exact T2Proof.localUniformizationTameCorankOne_of_ne_zero p r hp

end T2CharZero

end Singularity
