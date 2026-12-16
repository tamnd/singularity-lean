/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Hartogs.BoundaryFactor
import Singularity.Frames.Hartogs.CoeffBound
import Singularity.Frames.Hartogs.CommuteModMax
import Singularity.Frames.Hartogs.Defs
import Singularity.Frames.Hartogs.Descent
import Singularity.Frames.Hartogs.Preserve
import Singularity.Frames.Hartogs.Separable
import Singularity.Frames.Hartogs.Substitution
import Singularity.Frames.Hartogs.Translate

/-!
# Hartogs descent for flows

This folder proves step (G19) of item PC.7f of the plan for Statement P (issue #1432): the descent of the positivity of a flow from a generic translate of a local ring to the ring itself.

## Main results

* `Singularity.Hartogs.preserves_of_hartogs`: step (G19a), Hartogs preservation.
* `Singularity.Hartogs.doubleExpand_eq_subst_commuteSubst`: step (G19c), the double expansion of `α` then `φ` is that of `φ` then `α` after an explicit substitution of the variables of `φ`.
* `Singularity.Hartogs.coeff_commuteSubst_sub_X_mem`: step (G19d), for the rescaled flows every coefficient of `g_i - X_i` lies in the maximal ideal of `z`.
* `Singularity.Hartogs.commuteSubst_eq_X_of_commute`: step (G19d), the substitution of step (G19c) is the identity when the two double expansions agree up to the swap of the variables.
* `Singularity.Hartogs.genericTranslate`: the generic translate `ξ = z_P` of step (G19b), the localization of `z` at the translate prime `P` of `φ`, with `Singularity.Hartogs.mem_genericTranslate` and `Singularity.Hartogs.mem_maxSet_genericTranslate`.
* `Singularity.Hartogs.coeff_mem_translateIdeal`: the key lemma of step (G19b), under the commutation of step (G19c) with `g ≡ X` modulo `m_z`, the positive degree coefficients of `α(f)`, `f ∈ z`, lie in the translate prime `P` of `φ`.
* `Singularity.Hartogs.coeff_mem_maxSet_genericTranslate` and `Singularity.Hartogs.coeff_div_mem_maxSet_genericTranslate`: step (G19b), `α` preserves the generic translate `ξ`, the positive degree coefficients of `α(f)`, `f ∈ ξ`, lie in `m_ξ`, and so do those of `α(m)/m` for the unit multiples `m`.
* `Singularity.Hartogs.movesVisibly_of_movesVisibly_genericTranslate`: step (G19e), 7.16(c), if the substitution `g` of step (G19c) is `≡ X` modulo `m_z` and `α` moves the generic translate `ξ` visibly through unit multiples of the elements of a boundary set `M ⊆ z`, then it moves `z` visibly through `M`.
* `Singularity.Hartogs.mapsToUnitMultiple_of_isBoundarySection`: a flow that keeps a regular ring chart and maps `p` to a unit multiple maps every boundary section of `p` to a unit multiple, since a boundary section is a unit times a product of prime coordinates dividing `p` (`Singularity.exists_associated_prod_pow_of_dvd`) and each of them is a unit multiple by `Singularity.Hartogs.mapsToUnitMultiple_of_prime_dvd`.
* `Singularity.Hartogs.isSeparable_adjoin_of_span_D`: the separability input of step (G19e), `K` is separable algebraic over `k(t)` when the differentials of the `t_i` span `Ω[K⁄k]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
