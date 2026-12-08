/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2PBasis
import Singularity.Valuation.T2MonomialSection
import Singularity.Valuation.T2SupportChoice
import Singularity.Valuation.T2SupportSequence
import Singularity.Valuation.T2ChainExists
import Singularity.Valuation.T2CaseOneIrrational
import Singularity.Valuation.T2ConjugateSwap
import Singularity.Valuation.T2UnionPerturbation
import Singularity.Valuation.T2SupportFiniteIndex
import Singularity.Valuation.T2RationalSubfield
import Singularity.Valuation.T2MonomialTransform
import Singularity.Valuation.T2FiniteChainM
import Singularity.Valuation.T2Transfer
import Singularity.Valuation.T1Proof

/-!
# The Lean statements of Target T2

This file is part of the Lean work on Target T2 of the milestone HR2 (issue #580). Target T2 is the tame part of local uniformization in transcendence defect 1. Let `k` be an algebraically closed field of characteristic `p`, and let `K` be a function field over `k` of transcendence degree `r + 1`. Let `V` be a valuation of `K/k` of rank 1, with residue field `k` and rational rank `r`. Let `r` elements of the value group `Γ` be independent modulo `p`, that is `dim_{F_p} Γ/pΓ ≥ r`. Then `V` has local uniformization and `K` has the property M for `V`. The Lean statements are `Singularity.LocalUniformizationTameCorankOne p r` and `Singularity.PropertyMTameCorankOne p r` in `Singularity/Valuation/TameCorankOne.lean`. The handbook statement is Volume 9, Theorem 5.1.1.

## Main results

* `Singularity.T2Proof.t2Hypotheses_holds`: for a prime `p` and each `r`, the fourteen named hypotheses `Singularity.T2Assembly.T2Hypotheses p r` hold.
* `Singularity.T2Proof.localUniformizationTameCorankOne_holds`: for a prime `p` and each `r`, the statement `LocalUniformizationTameCorankOne p r` holds.
* `Singularity.T2Proof.propertyMTameCorankOne_holds`: for a prime `p` and each `r`, the statement `PropertyMTameCorankOne p r` holds.
* `Singularity.T2Proof.localUniformizationTameCorankOne_of_propertyMTameCorankOne`: for each `p` and `r`, the statement for the property M gives the statement for local uniformization.
* `Singularity.T2Proof.localUniformizationTameCorankOne_of_ne_zero` and `Singularity.T2Proof.propertyMTameCorankOne_of_ne_zero`: the same two statements for each `p ≠ 0`, with no condition that `p` is prime.

## The proof

This file only puts merged results together. `Singularity.T2Assembly.localUniformizationTameCorankOne_of_hypotheses` and `Singularity.T2Assembly.propertyMTameCorankOne_of_hypotheses` give the two statements from `T2Hypotheses p r`. The first theorem also uses the statement of Target T1, which is `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`. Each field of `T2Hypotheses p r` is a theorem of one module.

* `pBasis` (Proposition 3.55.7, part 1): `Singularity.T2PBasis.pBasisExists_holds`.
* `monomials` (Lemma 3.55.11): `Singularity.T2MonomialSection.monomialSection_holds`.
* `complete` (Lemma 3.55.18 and Proposition 3.55.19): `Singularity.T2SupportChoice.completeChoice_holds`.
* `completeSupport` (Lemma 3.55.15, part 4): `Singularity.T2SupportSequence.completeSupport_holds`.
* `chain` (Proposition 5.4.10): `Singularity.T2ChainExists.chainExists_holds`.
* `defect` (Proposition 5.4.9): `Singularity.T2CaseOneIrrational.defectStep_holds`.
* `tame` (Proposition 5.4.12): `Singularity.T2ConjugateSwap.tameDescent_holds`.
* `support` (Lemma 5.5.1, part 2): `Singularity.T2SupportSequence.supportSequence_holds`.
* `perturb` (Lemma 5.4.3): `Singularity.T2UnionPerturbation.perturbation_holds`.
* `change` (Theorem 5.5.3, step 2): `Singularity.T2SupportFiniteIndex.monomialChange_holds`.
* `rational` (Lemma 5.5.2 and Theorem 5.5.3, step 4): `Singularity.T2RationalSubfield.rationalSubfield_holds`.
* `chainM` (Lemma 5.5.6 and Proposition 5.5.8): `Singularity.T2MonomialTransform.chainM_holds`.
* `finiteChainM` (Proposition 5.9.2 and Lemma 5.9.3): `Singularity.T2FiniteChainM.finiteChainM_holds_of_prime`.
* `transfer` (Theorem 5.10.3): `Singularity.T2Transfer.transfer_holds`.

The property M gives local uniformization (`Singularity.hasLocalUniformization_of_hasPropertyM`, Volume 9, Lemma 3.45.6). So `PropertyMTameCorankOne p r` gives `LocalUniformizationTameCorankOne p r` for each `p`, with no use of Target T1. This is the theorem `localUniformizationTameCorankOne_of_propertyMTameCorankOne`.

A field `k` with `CharP k p` has `p = 0` or `p` prime (`CharP.char_is_prime_or_zero`). So for `p ≠ 0` with `p` not prime, there is no such field, and the two statements hold with no proof work. This gives the versions for `p ≠ 0`.

## The scope of the result

* The statements are about one class of valuations: rank 1, residue field `k`, rational rank `r`, and `dim_{F_p} Γ/pΓ ≥ r`. Local uniformization of all valuations in characteristic `p` in dimension 4 or more is not proved here. The wild case `dim_{F_p} Γ/pΓ < r` is Target T3 (`Singularity.LocalUniformizationWildCorankOne`). This file does not prove it. `Singularity.T3Main.localUniformizationWildCorankOne_holds` proves it in Lean for each `p` and `r` (Volume 9, Theorem 7.14.1 of the handbook).
* The case `p = 0` is not in this file. It is in `Archive/Singularity/Valuation/T2CharZero.lean`, which proves `T2Hypotheses 0 r` and the statements for `p = 0` and for each `p`. The proof for `p = 0` uses `localUniformizationTameCorankOne_of_propertyMTameCorankOne` and does not use Target T1.
* `#print axioms` of the main theorems shows only `propext`, `Classical.choice` and `Quot.sound`. The result has not yet been checked by a reader outside the project.

## References

* The handbook, Volume 9, Chapter 5 (Theorem 5.1.1, Corollary 5.10.5) and Section 3.55.
-/

namespace Singularity

namespace T2Proof

universe u

/-- **The fourteen hypotheses of Target T2.** For a prime `p` and each `r`, the named hypotheses `Singularity.T2Assembly.T2Hypotheses p r` hold. Each field is a theorem of one module of the project. -/
theorem t2Hypotheses_holds (p r : ℕ) [Fact p.Prime] : T2Assembly.T2Hypotheses.{u} p r where
  pBasis := T2PBasis.pBasisExists_holds p r
  monomials := T2MonomialSection.monomialSection_holds p r
  complete := T2SupportChoice.completeChoice_holds p r
  completeSupport := T2SupportSequence.completeSupport_holds p r
  chain := T2ChainExists.chainExists_holds
  defect := T2CaseOneIrrational.defectStep_holds p r
  tame := T2ConjugateSwap.tameDescent_holds p r
  support := T2SupportSequence.supportSequence_holds p r
  perturb := T2UnionPerturbation.perturbation_holds p r
  change := T2SupportFiniteIndex.monomialChange_holds p r
  rational := T2RationalSubfield.rationalSubfield_holds p r
  chainM := T2MonomialTransform.chainM_holds
  finiteChainM := T2FiniteChainM.finiteChainM_holds_of_prime p r
  transfer := T2Transfer.transfer_holds p

/-- **The Lean statement of Target T2 for local uniformization.** For a prime `p` and each `r`, the statement `Singularity.LocalUniformizationTameCorankOne p r` holds. The proof is `Singularity.T2Assembly.localUniformizationTameCorankOne_of_hypotheses` with `t2Hypotheses_holds` and the statement of Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`). -/
theorem localUniformizationTameCorankOne_holds (p r : ℕ) [Fact p.Prime] :
    LocalUniformizationTameCorankOne.{u} p r :=
  T2Assembly.localUniformizationTameCorankOne_of_hypotheses (t2Hypotheses_holds p r)
    (T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r)

/-- **The Lean statement of Target T2 for the property M.** For a prime `p` and each `r`, the statement `Singularity.PropertyMTameCorankOne p r` holds. The proof is `Singularity.T2Assembly.propertyMTameCorankOne_of_hypotheses` with `t2Hypotheses_holds`. -/
theorem propertyMTameCorankOne_holds (p r : ℕ) [Fact p.Prime] :
    PropertyMTameCorankOne.{u} p r :=
  T2Assembly.propertyMTameCorankOne_of_hypotheses (t2Hypotheses_holds p r)

/-- **The property M gives local uniformization in Target T2.** For each `p` and `r`, the statement `Singularity.PropertyMTameCorankOne p r` gives `Singularity.LocalUniformizationTameCorankOne p r`. The proof is `Singularity.hasLocalUniformization_of_hasPropertyM` (Volume 9, Lemma 3.45.6). It does not use Target T1, so it also applies for `p = 0`. -/
theorem localUniformizationTameCorankOne_of_propertyMTameCorankOne {p r : ℕ}
    (h : PropertyMTameCorankOne.{u} p r) : LocalUniformizationTameCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hg
  exact hasLocalUniformization_of_hasPropertyM (h k K hK htr V hV hres hr hg)

/-- **Target T2 for local uniformization, for `p ≠ 0`.** For each `p ≠ 0` and each `r`, the statement `Singularity.LocalUniformizationTameCorankOne p r` holds. If `p` is prime, this is `localUniformizationTameCorankOne_holds`. If not, no field has the characteristic `p` (`CharP.char_is_prime_or_zero`). -/
theorem localUniformizationTameCorankOne_of_ne_zero (p r : ℕ) (hp : p ≠ 0) :
    LocalUniformizationTameCorankOne.{u} p r := by
  by_cases hpr : p.Prime
  · haveI : Fact p.Prime := ⟨hpr⟩
    exact localUniformizationTameCorankOne_holds p r
  · intro k K _ _ _ _ _
    exact absurd ((CharP.char_is_prime_or_zero k p).resolve_right hp) hpr

/-- **Target T2 for the property M, for `p ≠ 0`.** For each `p ≠ 0` and each `r`, the statement `Singularity.PropertyMTameCorankOne p r` holds. If `p` is prime, this is `propertyMTameCorankOne_holds`. If not, no field has the characteristic `p` (`CharP.char_is_prime_or_zero`). -/
theorem propertyMTameCorankOne_of_ne_zero (p r : ℕ) (hp : p ≠ 0) :
    PropertyMTameCorankOne.{u} p r := by
  by_cases hpr : p.Prime
  · haveI : Fact p.Prime := ⟨hpr⟩
    exact propertyMTameCorankOne_holds p r
  · intro k K _ _ _ _ _
    exact absurd ((CharP.char_is_prime_or_zero k p).resolve_right hp) hpr

end T2Proof

end Singularity
