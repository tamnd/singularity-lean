/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.KeyPolynomial.Basic
import Singularity.Valuation.KeyPolynomial.Augmentation
import Singularity.Valuation.KeyPolynomial.MacLaneStep
import Singularity.Valuation.KeyPolynomial.MacLaneChain
import Singularity.Valuation.KeyPolynomial.MacLaneUnique
import Singularity.Valuation.KeyPolynomial.LimitAugmentation
import Singularity.Valuation.KeyPolynomial.LimitKeyPolynomial
import Singularity.Valuation.KeyPolynomial.MacLaneDiscrete
import Singularity.Valuation.KeyPolynomial.MacLaneVaquie
import Singularity.Valuation.KeyPolynomial.Divisibility

/-!
# Key polynomials and the chains of MacLane and Vaquié

This module collects the files on the key polynomials of MacLane and Vaquié for a valuation on `K[X]`. They prove the results of Volume 3, Section 3.3 of the handbook (node SG0000000Z), up to the theorem of MacLane-Vaquié (Theorem 3.3.5).

## Files

* `Singularity.Valuation.KeyPolynomial.Basic`: the key polynomials (Definition 3.3.3), the monomial valuation `[v; X, γ]` (Lemma 3.3.2) and the augmented valuation `[μ; φ, γ]` as a function (Definition 3.3.4).
* `Singularity.Valuation.KeyPolynomial.Augmentation`: the augmentation `[μ; φ, γ]` is a valuation, parts 1 and 2 and the first claim of part 3 of Theorem 3.3.5.
* `Singularity.Valuation.KeyPolynomial.MacLaneStep`: the step of MacLane, a monic polynomial of least degree with `μ(φ) < ν(φ)` is a key polynomial and gives `μ ≤ [μ; φ, ν(φ)] ≤ ν`.
* `Singularity.Valuation.KeyPolynomial.MacLaneChain`: the chain of MacLane of part 4 of Theorem 3.3.5 and its limit theorem for a value group that is discrete of rank 1.
* `Singularity.Valuation.KeyPolynomial.MacLaneUnique`: the choice of the key polynomial in the step of MacLane (Lemma 3.3.9) and the graded algebra of an augmentation (part 3 of Theorem 3.3.5).
* `Singularity.Valuation.KeyPolynomial.LimitAugmentation`: the continuous families of Vaquié, the limit key polynomials and the limit augmentation `[μ_∞; φ, γ]`.
* `Singularity.Valuation.KeyPolynomial.LimitKeyPolynomial`: a limit key polynomial is a key polynomial for the limit augmentation, and the limit step of MacLane-Vaquié.
* `Singularity.Valuation.KeyPolynomial.MacLaneDiscrete`: part 4 of Theorem 3.3.5 for a discrete valuation of rank 1, where a limit step can only be the last step.
* `Singularity.Valuation.KeyPolynomial.MacLaneVaquie`: the chain of MacLane-Vaquié with ordinary and limit steps for any value group, and part 4 of Theorem 3.3.5.
* `Singularity.Valuation.KeyPolynomial.Divisibility`: a key polynomial with a nonzero value is irreducible, and the degree of `φ` divides the degree of each key polynomial of `[μ; φ, γ]` with a nonzero value (MacLane).
-/
