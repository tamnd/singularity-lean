/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Perturbation
import Singularity.Valuation.T2UnionMaximal

/-!
# The hypotheses UnionBaseMaximal and Perturbation of Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580). The file `Singularity/Valuation/T2Perturbation.lean` proves the hypothesis `Singularity.T2Assembly.Perturbation` (Volume 9, Lemma 5.4.3 of the handbook) from the named hypothesis `Singularity.T2Perturbation.UnionBaseMaximal` (Lemma 5.4.1, part 3). The file `Singularity/Valuation/T2UnionMaximal.lean` proves that the union base is algebraically maximal (Theorem 5.11.3, part 1). This file joins the two results for a prime `p`.

## Main results

* `Singularity.T2UnionPerturbation.unionBaseMaximal_holds`: for a prime `p`, the named hypothesis `UnionBaseMaximal p r` holds.
* `Singularity.T2UnionPerturbation.perturbation_holds`: for a prime `p`, the hypothesis `Singularity.T2Assembly.Perturbation p r` of the assembly of Target T2 holds.

## What is not proved

* The other thirteen hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Lemma 5.4.1, part 3, Lemma 5.4.3 and Theorem 5.11.3, part 1.
-/

namespace Singularity

namespace T2UnionPerturbation

universe u

/-- **The union base is algebraically maximal** (Volume 9, Lemma 5.4.1, part 3, of the handbook, from Theorem 5.11.3, part 1). For a prime `p`, the named hypothesis `Singularity.T2Perturbation.UnionBaseMaximal p r` holds. This is `Singularity.T2UnionMaximal.isAlgebraicallyMaximalIn_unionBase`. -/
theorem unionBaseMaximal_holds (p r : ℕ) [hp : Fact p.Prime] :
    T2Perturbation.UnionBaseMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ hd hφ
  exact T2UnionMaximal.isAlgebraicallyMaximalIn_unionBase hp.out hS hd hφ

/-- **Perturbation over the union base** (Volume 9, Lemma 5.4.3 of the handbook). For a prime `p`, the hypothesis `Singularity.T2Assembly.Perturbation p r` of the assembly of Target T2 holds. This is `Singularity.T2Perturbation.perturbation_of_unionBaseMaximal` with `unionBaseMaximal_holds`. -/
theorem perturbation_holds (p r : ℕ) [Fact p.Prime] : T2Assembly.Perturbation.{u} p r :=
  T2Perturbation.perturbation_of_unionBaseMaximal (unionBaseMaximal_holds p r)

end T2UnionPerturbation

end Singularity
