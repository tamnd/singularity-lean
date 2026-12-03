/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Temkin.ConeRelationsFinite
import Singularity.Valuation.Temkin.PthRootImmediate
import Singularity.Valuation.Temkin.PthRootRamified
import Singularity.Valuation.Temkin.PthRootExtension
import Singularity.Valuation.Temkin.ArtinSchreierRamified
import Singularity.Valuation.Temkin.ArtinSchreierClass
import Singularity.Valuation.Temkin.PthRootDerivativeZero
import Singularity.Valuation.Temkin.FullNormalizationExamples

/-!
# The inseparable local uniformization of Temkin

This module collects the files on the inseparable local uniformization of Temkin and on the steps of degree `p` that come after it. They prove results of Volume 5, Chapter 4 of the handbook: the cone argument (Section 4.5), the defect and the approximation by `p`-th powers (Section 4.6), the Artin-Schreier step (Section 4.7) and the full normalization (Section 4.8).

Some files on these sections stay in `Singularity/Valuation` for now, because files of the tracks T1 and T2 import them: `ArtinSchreierDistance` (imported by `T2DistanceKernel`), `ArtinSchreierPeeling` (imported by `T1DistanceZero`) and `ArtinSchreierReducedForm` (imported by `T1DistanceFrobenius`). They move when those imports change.

## Files

* `Singularity.Valuation.Temkin.ConeRelationsFinite`: the combinatorial step of the cone argument, a set of exponents with the cone relations is finite (Section 4.5).
* `Singularity.Valuation.Temkin.PthRootImmediate`: a `p`-th root with no best approximation gives an immediate extension (Section 4.6, Lemma 4.6.5 and Theorem 4.6.6, part 2).
* `Singularity.Valuation.Temkin.PthRootRamified`: a `p`-th root with a best approximation gives a ramified extension (Section 4.6, Theorem 4.6.6).
* `Singularity.Valuation.Temkin.PthRootExtension`: two extensions of a valuation to a `p`-th root are equal, the residue field does not grow, and the index of the value groups is `1` or `p` (Section 4.6, Lemma 4.6.1, Lemma 4.6.4 and Corollary 4.6.7).
* `Singularity.Valuation.Temkin.ArtinSchreierRamified`: the best representative and the ramified Artin-Schreier step (Section 4.7).
* `Singularity.Valuation.Temkin.ArtinSchreierClass`: the algebra steps of the normal form of an Artin-Schreier class (Section 4.7).
* `Singularity.Valuation.Temkin.PthRootDerivativeZero`: the step `z^p = f(x)` when `f' = 0` (Section 4.8, Lemma 4.8.5).
* `Singularity.Valuation.Temkin.FullNormalizationExamples`: the algebra of two examples of the full normalization (Section 4.8, Examples 4.8.9 and 4.8.11).
-/
