/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2CharZeroMaximal
import Singularity.Valuation.T2SupportChoice

/-!
# The complete case and the change by monomials in residue characteristic 0

This file is part of the Lean work on Target T2 of the milestone HR2 (issue #580), for the case `p = 0`. Target T2 is the tame part of local uniformization in transcendence defect 1. The Lean statements are `Singularity.LocalUniformizationTameCorankOne p r` and `Singularity.PropertyMTameCorankOne p r` in `Singularity/Valuation/TameCorankOne.lean`, and the handbook statement is Volume 9, Theorem 5.1.1. This file proves the fields `complete` and `change` of `Singularity.T2Assembly.T2Hypotheses 0 r`. The handbook statements are Lemma 3.55.18, Proposition 3.55.19 and Theorem 5.5.3, step 2 of the proof, in Volume 9.

## Main results

* `Singularity.T2CharZeroComplete.supportStep_zero`: the hypothesis `Singularity.T2SupportChoice.SupportStep 0 r` holds.
* `Singularity.T2CharZeroComplete.supportChoice_zero`: the hypothesis `Singularity.T2CompleteChoice.SupportChoice 0 r` holds (Lemma 3.55.18).
* `Singularity.T2CharZeroComplete.completeChoice_zero`: the field `complete` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds (Lemma 3.55.18 and Proposition 3.55.19).
* `Singularity.T2CharZeroComplete.monomialChange_zero`: the field `change` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds (Theorem 5.5.3, step 2 of the proof).

## The proof

The proofs for a prime `p` use the prime `p` at two points only. First, the union base is algebraically maximal. For `p = 0` this is `Singularity.T2CharZeroMaximal.unionBaseMaximal_zero`. Second, the step of Lemma 3.55.18 changes `t` to `t + c z^p`. For `p = 0` the change is `t + c z`, with the exponent `q = 1` of `Singularity.T2SupportChoice.exists_supportStep`. A value `δ ∉ H` has `δ^1 ∉ H`, and each algebraic extension of a field of characteristic 0 is separable.

## What is not proved

* The field `chain` of `Singularity.T2Assembly.T2Hypotheses 0 r` is not proved in this file. So the statements `LocalUniformizationTameCorankOne 0 r` and `PropertyMTameCorankOne 0 r` are not proved in this file.
* The result is a result of this project. It has not been checked by a reader outside the project.

## References

* The handbook, Volume 9, Lemma 3.55.18, Proposition 3.55.19, Lemma 5.5.2 and Theorem 5.5.3.
-/

open IntermediateField

namespace Singularity

namespace T2CharZeroComplete

universe u

/-- **The step of the choice for `p = 0`** (Volume 9, Lemma 3.55.18, steps 2 to 4 of the proof, of the handbook). The hypothesis `Singularity.T2SupportChoice.SupportStep 0 r` holds. This is `Singularity.T2SupportChoice.exists_supportStep` with the exponent `q = 1`. Each algebraic extension of a field of characteristic 0 is separable. -/
theorem supportStep_zero (r : ℕ) : T2SupportChoice.SupportStep.{u} 0 r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ t hM hφ hC hind hsep a α ha htop
  have : CharZero k := CharP.charP_to_charZero k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine T2SupportChoice.exists_supportStep hS hM hφ
    (T2CharZeroMaximal.unionBaseMaximal_zero r k K Ω V W hS g x φ hM hφ) one_pos
    (fun _ _ hδ => by rwa [pow_one]) (fun t' z c _ halg => ?_) hC hind hsep a α ha htop
  have : CharZero (adjoin k (insert (t' + algebraMap k K c * z ^ 1) (Set.range x))) :=
    (algebraMap (adjoin k (insert (t' + algebraMap k K c * z ^ 1) (Set.range x))) K).charZero
  have := halg
  infer_instance

/-- **The choice of `t'` for `p = 0`** (Volume 9, Lemma 3.55.18 of the handbook). The hypothesis `Singularity.T2CompleteChoice.SupportChoice 0 r` holds. -/
theorem supportChoice_zero (r : ℕ) : T2CompleteChoice.SupportChoice.{u} 0 r :=
  T2SupportChoice.supportChoice_of_supportStep (T2CharZeroMaximal.unionBaseMaximal_zero r)
    (supportStep_zero r)

/-- **The complete case for `p = 0`** (Volume 9, Lemma 3.55.18 and Proposition 3.55.19 of the handbook, item B3 of issue #580). The field `complete` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds. -/
theorem completeChoice_zero (r : ℕ) : T2Assembly.CompleteChoice.{u} 0 r :=
  T2CompleteChoice.completeChoice_of_supportChoice (T2CharZeroMaximal.unionBaseMaximal_zero r)
    (supportChoice_zero r)

/-- **The change by monomials for `p = 0`** (Volume 9, Theorem 5.5.3, step 2 of the proof, of the handbook). The field `change` of `Singularity.T2Assembly.T2Hypotheses 0 r` holds. This is `Singularity.T2SupportFiniteIndex.monomialChange_of_unionBaseMaximal` with `Singularity.T2CharZeroMaximal.unionBaseMaximal_zero`. -/
theorem monomialChange_zero (r : ℕ) : T2Assembly.MonomialChange.{u} 0 r :=
  T2SupportFiniteIndex.monomialChange_of_unionBaseMaximal
    (T2CharZeroMaximal.unionBaseMaximal_zero r)

end T2CharZeroComplete

end Singularity
