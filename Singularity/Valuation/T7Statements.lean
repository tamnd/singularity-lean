/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.LocalUniformization
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# The statement of Target T7 with a regular center

This file states Target T7 with a regular center (Definition 11.1.3 of the textbook), the model form of the degree `p` step. The target G5 of the general target tree (`Singularity.General.G5` in `Singularity/General/Targets.lean`) is this statement for each prime `p` and each transcendence degree. The file has no proofs. The proofs that use the statement are in `Singularity/Valuation/T7Tower.lean` and `Singularity/General/G5DegreeP/Model.lean`.

* Target: T7 (milestone S14, issue #685); G5 of the general target tree (issue #1305).
* Handbook: Volume 9, Section 2.8; Volume 10, Definition 5.1.5, part 1.
* Status: open for each `n ≥ 4`. The cells 2, 3 and 4 of T7 are proved in Lean.
* Source: the textbook, Definition 11.1.3; note 20 of the target tree, Section 6.

## Main definitions

* `Singularity.RegularCenterPthRootStep p n`: Target T7 with a regular center, for the transcendence degree `n`. It is a `Prop`, not an axiom.

## The choices

The statement uses only `Singularity.IsFunctionField` and `Singularity.HasRegularCenter` of `Singularity/Statements/LocalUniformization.lean` and Mathlib. So the comparator can state it again in `comparator/Challenge.lean`. The file is in `manifests/statements.sha256`.
-/

universe u

namespace Singularity

/-- **Target T7 with a regular center** (Definition 11.1.3 of the textbook), for the transcendence degree `n`. Let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k`. Let `a ∈ K` not be a `p`-th power, let `L` be an extension of `K` and of `k` with `z ∈ L`, `z ^ p = a` and `L = K[z]`, and let `W` be a valuation subring of `L` over `V`. Let `s ⊆ K` be finite. If `V` has a regular center on an affine model of `K/k` that contains `s`, then `W` has a regular center on an affine model of `L/k` that contains the image of `s`.

The hypotheses on `K`, `V`, `a`, `L`, `z` and `W` are the hypotheses of `Singularity.LocalUniformizationPthRootStep`. This is a definition of a proposition, not an axiom. It gives Target T7 (`Singularity.localUniformizationPthRootStep_of_regularCenterPthRootStep`). It is open for `n ≥ 4` and `p` prime. -/
def RegularCenterPthRootStep (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
          ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  ∀ s : Finset K, HasRegularCenter k V (s : Set K) →
                    HasRegularCenter k W (algebraMap K L '' (s : Set K))

end Singularity
