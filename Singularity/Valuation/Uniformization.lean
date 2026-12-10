/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Uniformization.Divisorial
import Singularity.Valuation.Uniformization.MonomialGroundField
import Singularity.Valuation.Uniformization.MonomialFiniteExtension
import Singularity.Valuation.Uniformization.MonomialNegativeWeights
import Singularity.Valuation.Uniformization.PerronStep
import Singularity.Valuation.Uniformization.PerronAlgorithm
import Singularity.Valuation.Uniformization.PerronCoordinates
import Singularity.Valuation.Uniformization.PerronMatrix
import Singularity.Valuation.Uniformization.PerronMonomial
import Singularity.Valuation.Uniformization.Cores
import Singularity.Valuation.Uniformization.TrdegTwoHard
import Singularity.Valuation.Uniformization.TrdegTwoSplit
import Singularity.Valuation.Uniformization.ValueSemigroupBasis
import Singularity.Valuation.Uniformization.ParametersPrescribedValues
import Singularity.Valuation.Uniformization.PerronTie
import Singularity.Valuation.Uniformization.GammaChain
import Singularity.Valuation.Uniformization.LexWeights
import Singularity.Valuation.Uniformization.MomentCurve
import Singularity.Valuation.Uniformization.CosetPrimeAvoidance
import Singularity.Valuation.Uniformization.WeightedBlowupRankFour

/-!
# Local uniformization in the classical cases

This module collects files on local uniformization. They prove results of Volume 5 of the handbook: the local uniformization of Zariski in characteristic zero, the monomial valuations, and the monomialization by the Perron algorithm. Two files prove examples and propositions of Volume 3 that Volume 5 uses.

Some files of the topic stay in `Singularity/Valuation` for now, because files of the tracks T1 and OpenCase import them: `LocalUniformizationCells`, `LocalUniformizationCurves`, `LocalUniformizationMonomial`, `LocalUniformizationTrdegTwo`, `MonomialNormalForm`, `MonomialPBasisValues`, `MonomialValuationConstruction` and `UniformizationCorollaries`. The files `MonomialEndCases` and `MonomialInseparableStepProof` also stay there for now, because an open pull request changes them.

## Files

* `Singularity.Valuation.Uniformization.Divisorial`: a valuation ring that is essentially of finite type has local uniformization, and so has each divisorial valuation (Volume 3, Proposition 4.1.8).
* `Singularity.Valuation.Uniformization.MonomialGroundField`: the value group and the residue field of a monomial valuation (Volume 5, Lemma 2.1.2), the change of the ground field (Volume 5, Lemma 1.4.2), and the monomial case over `k(y)` (Volume 5, Corollary 2.1.6).
* `Singularity.Valuation.Uniformization.MonomialFiniteExtension`: the theorem of Knaf-Kuhlmann in the case without ramification, defect and splitting (Volume 5, Theorem 2.2.1).
* `Singularity.Valuation.Uniformization.MonomialNegativeWeights`: the claim `𝔪_v ∩ k[u, w] = (u)` for the monomial valuation with negative weights (Volume 3, Example 1.6.7).
* `Singularity.Valuation.Uniformization.PerronStep`: the elementary steps and the runs of the Perron algorithm (Volume 5, Section 2.3).
* `Singularity.Valuation.Uniformization.PerronAlgorithm`: the Perron algorithm makes a Laurent monomial of positive value a monomial (Volume 5, Section 2.3).
* `Singularity.Valuation.Uniformization.PerronCoordinates`: the charts of the Perron algorithm and the monomial valuations in the new coordinates (Volume 5, Corollary 2.3.11).
* `Singularity.Valuation.Uniformization.PerronMatrix`: the matrix of a run of the Perron algorithm and a second proof of the lattice lemma (Volume 5, Proposition 2.3.10).
* `Singularity.Valuation.Uniformization.PerronMonomial`: the monomialization of a polynomial by the Perron algorithm (Volume 5, Section 2.3).
* `Singularity.Valuation.Uniformization.Cores`: the algebraic and numerical cores of results of Volume 5, Chapters 1 to 4.
* `Singularity.Valuation.Uniformization.TrdegTwoHard`: the reduction of local uniformization in transcendence degree 2 to the hard rest of the valuations with an algebraic residue field (Volume 5, Proposition 3.1.2).
* `Singularity.Valuation.Uniformization.TrdegTwoSplit`: the hypothesis `LocalUniformizationTrdegTwoHard` for this hard rest and the case split that reduces `LocalUniformizationTrdegTwo` to it. The main line imports this file (Volume 5, Proposition 3.1.2).
* `Singularity.Valuation.Uniformization.ValueSemigroupBasis`: the value semigroup of a ring with fraction field `K` contains a basis of a value group of rank at least 2 (Lemma 3.1 of the research note on `LU^reg`, Volume 9, Section 12.18, Target T8).
* `Singularity.Valuation.Uniformization.ParametersPrescribedValues`: a noetherian local ring dominated by a valuation of rank 1 has a system of parameters with prescribed values (Lemma 3.2 of the research note on `LU^reg`, Volume 9, Section 12.18, Target T8).
* `Singularity.Valuation.Uniformization.PerronTie`: the toric step in at most 3 variables. The measure `‖γ‖ = ∑ |D i|` drops at each monoidal transform with a center `(t_i, t_j)`, so the descent ends (Lemma 3.3 of the research note on (MON), Volume 9, Section 12.18, Target T8).
* `Singularity.Valuation.Uniformization.GammaChain`: the arithmetic core of (MON) in dimension 2. Along the quadratic transforms, the values of the two parameters become independent over `ℤ` (Theorem 2.3 of the research note on (MON), Volume 9, Section 12.18, Target T8).
* `Singularity.Valuation.Uniformization.LexWeights`: lexicographic weights for an ordered group with a finite chain of convex subgroups with archimedean layers. Real additive forms `λ_1, ..., λ_h` with `ker(λ_1, ..., λ_j) = Γ_j` give an injective order-preserving map to `ℝ^h` with the lexicographic order (Lemma 3.1, part 3, of the research note on `LU^reg` in rank 3 and 4, Volume 9, Section 12.18, Target T8).
* `Singularity.Valuation.Uniformization.MomentCurve`: positivity along the moment curve `λ_1 + ε λ_2 + ... + ε^{h-1} λ_h`. A real polynomial with a positive lowest coefficient is positive on some `(0, ε_1]`, and a point of the moment curve in the interior of `τ` gives `λ(d) > 0` lexicographically when `x · d ≥ 0` on `τ` (statement (∗) and Lemma 3.2 of the research note on `LU^reg` in rank 3 and 4, Volume 9, Section 12.18, Target T8).
* `Singularity.Valuation.Uniformization.CosetPrimeAvoidance`: prime avoidance for cosets. If `x + I` lies in a finite union of prime ideals, then `(x) + I` lies in one of them (Kaplansky, Theorem 124, used in Lemma 3.9 of the research note on `LU^reg` in rank 3 and 4, Volume 9, Section 12.18, Target T8).
* `Singularity.Valuation.Uniformization.WeightedBlowupRankFour`: the exponents of the toric step in rank 4. The dual basis `d_k = e_k - t e_4`, `d_4 = e_4`, the ideal `𝒥_0 = (T_1, T_2, T_3, T_4^t)` and the chart `k[T^{d_1}, ..., T^{d_4}]` (Example 3.5 of the research note on `LU^reg` in rank 3 and 4, Volume 9, Section 12.18, Target T8).
-/
