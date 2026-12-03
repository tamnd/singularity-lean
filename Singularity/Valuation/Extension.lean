/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.ApproximationIncomparable
import Singularity.Valuation.Extension.ApproximationRankOne
import Singularity.Valuation.Extension.Coarsening
import Singularity.Valuation.Extension.CoarseningValueGroup
import Singularity.Valuation.Extension.DecompositionFieldImmediate
import Singularity.Valuation.Extension.Defect
import Singularity.Valuation.Extension.DegreeEquality
import Singularity.Valuation.Extension.EtaleGeneratorExistence
import Singularity.Valuation.Extension.EtaleGeneratorInertia
import Singularity.Valuation.Extension.EtaleLemma
import Singularity.Valuation.Extension.FundamentalInequality
import Singularity.Valuation.Extension.FundamentalInequalityGeneral
import Singularity.Valuation.Extension.FundamentalInequalityIndependent
import Singularity.Valuation.Extension.FundamentalInequalitySeveral
import Singularity.Valuation.Extension.HenselizationCompositum
import Singularity.Valuation.Extension.HenselizationImmediate
import Singularity.Valuation.Extension.RamificationResidueBound
import Singularity.Valuation.Extension.RamificationResidueOne

/-!
# Extensions of valuations

This module collects the files on extensions of valuations of Volume 3, Chapter 3 of the handbook: the fundamental inequality, the approximation lemma, the coarsening of a valuation, the decomposition and inertia fields, the étale generators and the henselization. The milestone issue tamnd/singularity#6 plans this folder.

## Files

* `Singularity.Valuation.Extension.ApproximationIncomparable`: Volume 3, Lemma 3.1.5. Approximation for finitely many incomparable valuation rings of each rank, and Lemma 3.1.5 (2) for archimedean value groups without a hypothesis on `x`.
* `Singularity.Valuation.Extension.ApproximationRankOne`: Volume 3, Lemma 3.1.5 (2). Approximation for valuations of rank 1, from part (1) of the lemma.
* `Singularity.Valuation.Extension.Coarsening`: Volume 3, Lemma 2.3.2, part 1. The coarsening of a valuation ring along a subgroup of the value group, its units and its maximal ideal.
* `Singularity.Valuation.Extension.CoarseningValueGroup`: Volume 3, Lemma 2.3.2, part 1. The value group of the coarsening along a convex subgroup `H` is isomorphic to `Γ / H`.
* `Singularity.Valuation.Extension.DecompositionFieldImmediate`: Volume 3, Section 3.2 and Volume 5, Lemma 1.3.3. `W` is the only extension of `W ∩ F^Z` to `L`, and in the Galois case `W ∩ F^Z` has the residue field and the value group of `W ∩ F`.
* `Singularity.Valuation.Extension.Defect`: Volume 3, Definition 3.2.1 and Volume 5, Section 1.3. The ramification index `e`, the residue degree `f` and the defect `d = n / (e f)` of a finite extension of subfields of a valued field, the inequality `e f ≤ n`, the tower laws, and `d = 1` if and only if `n = e f`.
* `Singularity.Valuation.Extension.DegreeEquality`: Volume 3, Theorem 3.1.2 and Volume 5, Proposition 2.2.9. The fundamental inequality for two extensions, and the degree equality `[Kv : K_0v_0] = [K : K_0]` if and only if `e = 1`, `d = 1` and `[H(K) : H] = [K : F]`. If the degree equality holds, the extension of the valuation is unique. The hypothesis `d = 1` is explicit, because the stability theorem is not proved.
* `Singularity.Valuation.Extension.EtaleGeneratorExistence`: Volume 5, Lemma 1.3.3, part 2, in the case of one extension. If the residue extension is separable of degree `[K : K₀]`, then `K/K₀` has an étale generator.
* `Singularity.Valuation.Extension.EtaleGeneratorInertia`: Volume 5, Lemma 1.3.3, part 2, in its Galois form. A subfield of the inertia field has an étale generator, and local uniformization goes up from `W ∩ F` to `W ∩ K`.
* `Singularity.Valuation.Extension.EtaleLemma`: Volume 5, Lemma 1.3.3. The étale lemma from the henselization: if the residue extension is separable and `[H(K) : H] ≤ f` for the henselization `H`, then `K/F` has an étale generator, and local uniformization goes up from `W ∩ F` to `W ∩ K`.
* `Singularity.Valuation.Extension.FundamentalInequality`: Volume 3, Section 3.1. Theorem 3.1.2 for the primes of a finite flat extension and for Dedekind domains, and Proposition 3.1.6 in full.
* `Singularity.Valuation.Extension.FundamentalInequalityGeneral`: Volume 3, Theorem 3.1.2 in full: `∑ e_l f_l ≤ [L : K]` for distinct extensions in each rank and for each `g`.
* `Singularity.Valuation.Extension.FundamentalInequalityIndependent`: Volume 3, Theorem 3.1.2 in each rank, when the valuation rings are pairwise independent.
* `Singularity.Valuation.Extension.FundamentalInequalitySeveral`: Volume 3, Theorem 3.1.2 for several extensions in rank 1, with the approximation theorem and the linear independence step.
* `Singularity.Valuation.Extension.HenselizationCompositum`: Volume 3, Section 3.4, Volume 3, Definition 3.2.1 and Volume 5, Lemma 1.3.3. The henselization of an algebraic extension `K/F` is the compositum `H K` with the henselization `H` of `F`, the degree formula `[K^h : F^h] = e f d`, and the étale lemma from `e = 1`, `d = 1` and a separable residue extension.
* `Singularity.Valuation.Extension.HenselizationImmediate`: Volume 3, Chapter 3 and Volume 5, Lemma 1.3.3. The henselization is immediate, it meets each Galois extension in the decomposition field, and an algebraic extension of a henselian field has exactly one valuation ring over the base.
* `Singularity.Valuation.Extension.RamificationResidueBound`: Volume 3, Corollary 2.1.3, and Theorem 3.1.2 for one extension. For a finite extension `L/K`, `e` and `f` are finite and `e f ≤ [L : K]`.
* `Singularity.Valuation.Extension.RamificationResidueOne`: Volume 5, Example 3.2.1, part 2, in an abstract form. Criteria for `e = 1` and `f = 1`.

## Files that stay in `Singularity/Valuation`

These files of the topic stay in `Singularity/Valuation` for now, because a file of the tracks T1, T6 or OpenCase imports them. They move when those imports change.

* `Singularity.Valuation.CompositeValuation`: imported by `OpenCaseNonAbhyankar`, `T6Coarsening` and `T6CompleteCase`.
* `Singularity.Valuation.DecompositionField`: imported by `T1HenselInvariance` and `T1LocalUniformization`.
* `Singularity.Valuation.EtaleGenerator`: imported by `T1EtaleLift` and `T1MonomialChart`.
* `Singularity.Valuation.ExtensionComparable`: imported by `T1CompleteCase`, `T1HenselizationDense` and `T1MonomialAlgMax`.
* `Singularity.Valuation.FundamentalInequalityOverring`: imported by `T6CompleteCase`.
* `Singularity.Valuation.InertiaField`: imported by `T1TameExtension`.
-/
