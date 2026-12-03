/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1RationalFrobenius
import Singularity.Valuation.T2TameRootChange

/-!
# The Lean statement of Target T1

This file is part of the Lean work on Target T1 (milestone S10, issue #509). Target T1 is a case of local uniformization in characteristic `p`. Let `k` be an algebraically closed field of characteristic `p`, and let `K` be a function field over `k` of transcendence degree `r + 1`. Let `V` be a valuation of `K/k` of rank 1, with residue field `k` and a finitely generated value group of rational rank `r`. Then `V` has local uniformization. The Lean statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated p r` in `Singularity/Valuation/DefectOneFinitelyGenerated.lean`.

## Main results

* `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`: for a prime `p` and each `r`, the statement `LocalUniformizationDefectOneFinitelyGenerated p r` holds.
* `Singularity.T1Proof.localUniformizationDefectOneFinitelyGeneratedFour_holds`: for a prime `p`, the statement in dimension 4 (`r = 3`) holds.

## The proof

This file only puts two merged results together.

* `Singularity.T2TameRootChange.tameRootChange_holds` (#662) proves the named hypothesis `Singularity.T2TieRational.TameRootChange p r`. This is the tame base change of Step 0 of Theorem 4.4.2 of Volume 9 of the handbook (Lemma 4.3.1 (1), Lemma 4.3.4 and Lemma 4.3.4A).
* `Singularity.T1RationalFrobenius.localUniformizationDefectOneFinitelyGenerated_of_tameRootChange` (#661) gives the statement of Target T1 for a prime `p` from `TameRootChange p r`.

The second result uses all the other parts of the proof. These are the descent of Volume 9, Sections 4.5 and 4.6 (`Singularity.T1Final`, `Singularity.T1Assembly`), the irrational case of Case 1 of Theorem 4.4.4 (`Singularity.T2RadicalBase.caseOneIrrational_holds`, #656), and the rational case of Case 1 (`Singularity.T1RationalFrobenius.frobeniusDescentRational_holds`, #661, and `Singularity.T2TieRational.tieRational_of_tameRootChange`, #654).

## The scope of the result

* The statement is about one class of valuations: rank 1, residue field `k`, and a finitely generated value group. Local uniformization of all valuations in characteristic `p` in dimension 4 or more is not proved here.
* The case `p = 0` is not in this file. In characteristic 0, local uniformization is a theorem of Zariski.
* `#print axioms` of the two main theorems shows only `propext`, `Classical.choice` and `Quot.sound`. The result has not yet been checked by a reader outside the project.

## References

* The handbook, Volume 9, Part 4 (Sections 4.2 to 4.8).
-/

namespace Singularity

namespace T1Proof

universe u

/-- **The Lean statement of Target T1.** For a prime `p` and each `r`, the statement `Singularity.LocalUniformizationDefectOneFinitelyGenerated p r` holds. This means that a valuation of rank 1 of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, with residue field `k` and a finitely generated value group of rational rank `r`, has local uniformization. The proof is `Singularity.T1RationalFrobenius.localUniformizationDefectOneFinitelyGenerated_of_tameRootChange` with `Singularity.T2TameRootChange.tameRootChange_holds`. -/
theorem localUniformizationDefectOneFinitelyGenerated_holds (p r : ℕ) [Fact p.Prime] :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  T1RationalFrobenius.localUniformizationDefectOneFinitelyGenerated_of_tameRootChange p r
    T2TameRootChange.tameRootChange_holds

/-- **The Lean statement of Target T1 in dimension 4.** For a prime `p`, the statement `Singularity.LocalUniformizationDefectOneFinitelyGeneratedFour p` holds: the case `r = 3` of `localUniformizationDefectOneFinitelyGenerated_holds`. -/
theorem localUniformizationDefectOneFinitelyGeneratedFour_holds (p : ℕ) [Fact p.Prime] :
    LocalUniformizationDefectOneFinitelyGeneratedFour.{u} p :=
  localUniformizationDefectOneFinitelyGenerated_holds p 3

end T1Proof

end Singularity
