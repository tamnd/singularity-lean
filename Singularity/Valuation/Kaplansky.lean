/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Kaplansky.Defs
import Singularity.Valuation.Kaplansky.Lemma5
import Singularity.Valuation.Kaplansky.Taylor
import Singularity.Valuation.Kaplansky.Transcendental
import Singularity.Valuation.Kaplansky.Algebraic
import Singularity.Valuation.Kaplansky.Lemma8
import Singularity.Valuation.Kaplansky.Bridge

/-!
# Pseudo Cauchy sequences after Kaplansky

This file imports the formalization of the core of the theory of pseudo Cauchy sequences of [Kap42], in the folder `Singularity/Valuation/Kaplansky/`. The valuations are multiplicative, with values in a linearly ordered commutative group with zero, and the rank is arbitrary. The sequences are indexed by a linearly ordered type `ι` with a successor function, no largest element and an element. This covers the ordinals below a limit ordinal of [Kap42] and the sequences indexed by `ℕ` of the other files of the repository. The file `Bridge` uses `ι = ℕ`.

## The files

* `Defs`: pseudo Cauchy sequences, pseudo limits, the transcendental and the algebraic type, immediate extensions, and Lemma 1 of [Kap42] on the values `v (y - a n)`.
* `Lemma5`: Lemma 5 of [Kap42], a dominant term among the terms `c_j * g n ^ j`.
* `Taylor`: the Taylor expansion with Hasse derivatives, and the value of a polynomial at a pseudo limit.
* `Transcendental`: Theorem 2 of [Kap42]. A sequence of transcendental type gives an immediate extension `K(X)`, and this extension is unique up to a valued isomorphism.
* `Algebraic`: Theorem 3 of [Kap42]. A sequence of algebraic type with no pseudo limit in `K` gives an immediate algebraic extension `K[X] / (q)`. Its uniqueness, and the consequence that in an algebraically maximal field each such sequence is of transcendental type.
* `Lemma8`: Lemma 8 of [Kap42] for each polynomial.
* `Bridge`: the connection with the definitions of `Singularity.Valuation.PropertyM` and `Singularity.Valuation.KaplanskyAlgebraic`, and Theorem 3 of [Kap42] inside an algebraically closed field.

## What is not proved

* Theorem 4 and Theorem 5 of [Kap42] (the uniqueness of maximal immediate extensions under the hypothesis A of Kaplansky) are not proved here.
* The leaves `Singularity.QFChainChoices` and `Singularity.ValuedBasisShift` of Target T5 stay open. These files give some of their inputs.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321.
-/
