/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Rulings.Rulings
import Singularity.Valuation.T7Rulings.Hermitian
import Singularity.Valuation.T7Rulings.LeastTerms
import Singularity.Valuation.T7Rulings.Residue

/-!
# Rulings and residue lines for Target T7

This is the root file of the folder `Singularity/Valuation/T7Rulings`. It is part of the Lean work on Target T7, box B7 of issue #685. It imports the files of the folder.

* `Singularity.Valuation.T7Rulings.Rulings`: Section 11.61 of Volume 9 of the handbook, rulings and one-term elements. This covers the algebraic parts of Lemma 11.61.1, Proposition 11.61.2 and Exercise 4.
* `Singularity.Valuation.T7Rulings.Hermitian`: Section 11.61, the Hermitian example. This covers the algebraic parts of Theorem 11.61.4 (`b_*` is not a `p`-th power, the isomorphism of the coordinate rings, the Hermitian form with its partial derivatives and the relation of Euler, the support and the least term of `f_*`, and `d f_*`) and Exercises 1, 2 and 3.
* `Singularity.Valuation.T7Rulings.LeastTerms`: Section 11.61, the bookkeeping of the least values of Theorem 11.61.6, Corollary 11.61.7, Example 11.61.8 and Exercise 5.
* `Singularity.Valuation.T7Rulings.Residue`: Section 11.62, the exceptional tie and residue lines. This covers the algebraic, lattice and arithmetic parts of Lemma 11.62.1, Theorem 11.62.2, Proposition 11.62.3, Theorem 11.62.4, Corollary 11.62.5, Proposition 11.62.6, Examples 11.62.7 and 11.62.8 and the exercises.

* Target: T7, Level 7, box B7.
* Handbook: Volume 9, Sections 11.61 and 11.62.
* Status: the algebraic, lattice, valuation and arithmetic parts are proved. The geometry (smooth proper models, pluricanonical forms, the valuative criterion, the geometry of the Hermitian surface, the valuations of [Kuh10c], blow-ups and the sequence of Definition 11.11.2, the fundamental inequality, Lemma 11.53.4 and Theorem 11.53.5) is not in Lean. Where it is used, it enters as an explicit hypothesis. Problems 11.61.9 and 11.62.10 are open.
-/
